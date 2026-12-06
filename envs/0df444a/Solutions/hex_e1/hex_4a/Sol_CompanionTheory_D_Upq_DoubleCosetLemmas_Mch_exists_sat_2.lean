-- Prove2me | solution 2 for CompanionTheory.D.Upq.DoubleCosetLemmas.Mch.exists_sat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T18:46:12.717674+00:00
-- url     : https://prove2.me/submissions/a5e3d6b5-fef0-409a-93dd-edbcfc09af80

import Definitions.hex_c2.hex_33.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_MatchB
import Definitions.hex_ff.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SatakeDeterminesSphericalHeckeCharacterGL
import Definitions.hex_40.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SatakeVectorIffInverseDoubleCosetsStatement
import Definitions.hex_14.hex_c9.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_DosetIndMemMtSub
import Theorems.hex_cb.hex_c1.Thm_Formalism_HC_D7_exists_rep
import Theorems.hex_9c.hex_7a.Thm_GlobalTheory_BesselCompare_exists_rep
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_a4.hex_96.Thm_GlobalTheory_LFun_HasParam_exists_vec
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_8a.hex_c4.Thm_GlobalTheory_LFun_HasSatGL_exists_vec
import Theorems.hex_96.hex_81.Thm_GlobalTheory_LFun_HasSatU_exists_vec
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_96.hex_57.Thm_GlobalTheory_LFun_hasSatGL_psFunGL
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.Upq CompanionTheory.D.Upq.DoubleCosetLemmas CompanionTheory.D.Upq.DoubleCosetLemmas.Mch
open NumberField IsDedekindDomain Matrix Formalism.UG GlobalTheory.PRep GlobalTheory.LFun GlobalTheory.LGrp GlobalTheory.WeylGL
open GlobalTheory.LFun.SatCompare GlobalTheory.CompanionTheory.Ipf.Val
open GlobalTheory.SplitHecke (IntM GInt Hk Reps tr yw nKer)
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)}
local notation "𝒪" => HeightOneSpectrum.adicCompletionIntegers K v
namespace CompanionTheory.D.Upq.DoubleCosetLemmas.Mch
theorem _root_.solution (m : ℕ) (B : Multiset ℂˣ) (hB : B.card = m) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
      (ρ : Representation ℂ (GL (Fin m) (Cv v)) V) (x : V), IsSatVecGL v ρ x B := by
  obtain ⟨α, rfl⟩ : ∃ α : Fin m → ℂˣ, Finset.univ.val.map α = B := by
    obtain ⟨l, rfl⟩ := Quot.exists_rep B
    obtain rfl : l.length = m := hB
    exact ⟨l.get, by rw [Fin.univ_val_map, List.ofFn_get]; rfl⟩
  obtain ⟨x, hx⟩ := (hasSatGL_psFunGL (w := v) α).exists_vec
  exact ⟨_, _, _, _, x, hx⟩
end CompanionTheory.D.Upq.DoubleCosetLemmas.Mch
