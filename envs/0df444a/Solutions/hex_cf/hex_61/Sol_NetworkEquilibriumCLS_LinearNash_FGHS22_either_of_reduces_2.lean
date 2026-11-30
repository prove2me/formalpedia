-- Prove2me | solution 2 for NetworkEquilibriumCLS.LinearNash.FGHS22.either_of_reduces
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:47:01.330593+00:00
-- url     : https://prove2.me/submissions/32698984-1fe9-4e48-8abc-3a273e51a172

import Mathlib
import Definitions.hex_2b.hex_28.Def_NetworkEquilibriumCLS_LinearNash_EitherSolution
import Definitions.hex_f6.hex_56.Def_LinearChoresCLS_LinearNashCodec
import Theorems.hex_81.hex_8d.Thm_NadlerCLS_decoder_of_clib
import Theorems.hex_80.hex_c3.Thm_CookPvsNP_polyTimeComputable_tagged_pair
import Theorems.hex_02.hex_8c.Thm_CookPvsNP_polyTimeComputable_comp
set_option autoImplicit false

namespace EIAux
open Turing.MultiTapeTM

theorem hEnc_poly : ComputableInPolyTime
    (fun x : List Bool × List Bool => NetworkEquilibriumCLS.LinearNash.encNat x.1.length ++ x.1 ++ x.2)
    (encPair encBits encBits) encBits :=
  ComputableInPolyTime.of_tidy
    (ComputableTidilyInPolyTime.bitsAppend
      (ComputableTidilyInPolyTime.bitsAppend
        (LinearChoresCLS.Codec.lnNat_poly.comp (ComputableTidilyInPolyTime.unary_to_binary.comp
          (ComputableTidilyInPolyTime.length_bits.comp (ComputableTidilyInPolyTime.fst _ _))))
        (ComputableTidilyInPolyTime.fst _ _))
      (ComputableTidilyInPolyTime.snd _ _))

theorem hFst_poly : ComputableInPolyTime (fun x : List Bool × List Bool => x.1)
    (encPair encBits encBits) encBits :=
  ComputableInPolyTime.of_tidy (ComputableTidilyInPolyTime.fst _ _)

theorem hSnd_poly : ComputableInPolyTime (fun x : List Bool × List Bool => x.2)
    (encPair encBits encBits) encBits :=
  ComputableInPolyTime.of_tidy (ComputableTidilyInPolyTime.snd _ _)

theorem hTl_poly : ComputableInPolyTime (fun x : List Bool × List Bool => x.2.tail)
    (encPair encBits encBits) encBits :=
  ComputableInPolyTime.of_tidy
    (ComputableTidilyInPolyTime.bitsTail.comp (ComputableTidilyInPolyTime.snd _ _))

theorem hCons_poly : ComputableInPolyTime (fun x : List Bool × List Bool => x.2.headD false :: x.1)
    (encPair encBits encBits) encBits :=
  ComputableInPolyTime.of_tidy
    (ComputableTidilyInPolyTime.bitsCons
      ((ComputableTidilyInPolyTime.headD (encA := encBool) false).comp
        (ComputableTidilyInPolyTime.snd _ _))
      (ComputableTidilyInPolyTime.fst _ _))

theorem hSel_poly : ComputableInPolyTime
    (fun x : List Bool × List Bool => if x.1.headD false then x.2 else x.1.tail)
    (encPair encBits encBits) encBits :=
  ComputableInPolyTime.of_tidy
    (ComputableTidilyInPolyTime.ite'
      ((ComputableTidilyInPolyTime.headD (encA := encBool) false).comp
        (ComputableTidilyInPolyTime.fst _ _))
      (ComputableTidilyInPolyTime.snd _ _)
      (ComputableTidilyInPolyTime.bitsTail.comp (ComputableTidilyInPolyTime.fst _ _)))

end EIAux

open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.FGHS22 in
theorem solution (S A B : SearchProblem) (hA : SearchReduces S A) (hB : SearchReduces S B) :
    SearchReduces S (EitherSolution A B) := by
  obtain ⟨fA, gA, hfA, hgA, cA⟩ := hA
  obtain ⟨fB, gB, hfB, hgB, cB⟩ := hB
  obtain ⟨E, hE, sE⟩ := NadlerCLS.decoder_of_clib _ EIAux.hEnc_poly
  obtain ⟨P1, hP1, sP1⟩ := NadlerCLS.decoder_of_clib _ EIAux.hFst_poly
  obtain ⟨P2, hP2, sP2⟩ := NadlerCLS.decoder_of_clib _ EIAux.hSnd_poly
  obtain ⟨T, hT, sT⟩ := NadlerCLS.decoder_of_clib _ EIAux.hTl_poly
  obtain ⟨C, hC, sC⟩ := NadlerCLS.decoder_of_clib _ EIAux.hCons_poly
  obtain ⟨L, hL, sL⟩ := NadlerCLS.decoder_of_clib _ EIAux.hSel_poly
  have hF := CookPvsNP.polyTimeComputable_comp _ E (CookPvsNP.polyTimeComputable_tagged_pair fA fB hfA hfB) hE
  have hQ := CookPvsNP.polyTimeComputable_tagged_pair P1 T hP1 hT
  have hGA := CookPvsNP.polyTimeComputable_comp _ gA hQ hgA
  have hGB := CookPvsNP.polyTimeComputable_comp _ gB hQ hgB
  have hR1 := CookPvsNP.polyTimeComputable_comp _ C
    (CookPvsNP.polyTimeComputable_tagged_pair _ P2 hGA hP2) hC
  have hR := CookPvsNP.polyTimeComputable_comp _ L
    (CookPvsNP.polyTimeComputable_tagged_pair _ _ hR1 hGB) hL
  refine ⟨_, _, hF, hR, fun s hs => ?_⟩
  obtain ⟨vA, aA⟩ := cA s hs
  obtain ⟨vB, aB⟩ := cB s hs
  have hfs : (E ∘ fun x => (fA x).map (some ∘ Sum.inl) ++ none :: (fB x).map (some ∘ Sum.inr)) s =
      encNat (fA s).length ++ fA s ++ fB s := by
    simp only [Function.comp_apply]; rw [sE]
  rw [hfs]
  refine ⟨⟨fA s, fB s, vA, vB, rfl⟩, fun t ht => ?_⟩
  obtain ⟨a, b, -, -, he, hans⟩ := ht
  have he' : encNat a.length ++ (a ++ b) = encNat (fA s).length ++ (fA s ++ fB s) := by
    simpa only [List.append_assoc] using he.symm
  have hlen : a.length = (fA s).length := by
    have h1 := LinearChoresCLS.Codec.natVal_spec a.length (a ++ b)
    rw [he', LinearChoresCLS.Codec.natVal_spec] at h1
    exact h1.symm
  have hab : a ++ b = fA s ++ fB s := by
    have h1 := LinearChoresCLS.Codec.natRest_spec a.length (a ++ b)
    rw [he', LinearChoresCLS.Codec.natRest_spec] at h1
    exact h1.symm
  obtain ⟨rfl, rfl⟩ := List.append_inj hab hlen
  rcases hans with ⟨u, rfl, hu⟩ | ⟨u, rfl, hu⟩
  · have key := aA u hu
    simp only [Function.comp_apply]
    rw [sP1, sT, sP2, sC]
    simp only [List.tail_cons, List.headD_cons]
    rw [sL]
    simpa using key
  · have key := aB u hu
    simp only [Function.comp_apply]
    rw [sP1, sT, sP2, sC]
    simp only [List.tail_cons, List.headD_cons]
    rw [sL]
    simpa using key
