-- Prove2me | solution 1 for GlobalTheory.FlagZ.exists_eq_flagPt_of_valuationRing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T19:47:13.618722+00:00
-- url     : https://prove2.me/submissions/7ca10694-bb4d-4108-9f82-17b55d08a27b

import Mathlib
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_05.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOfValILeOne
import Definitions.hex_49.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagOrbitMapSurjective
import Theorems.hex_50.hex_ce.Thm_GlobalTheory_Cartier_IsDivOfForm_unique
import Theorems.hex_cd.hex_b8.Thm_GlobalTheory_Cartier_Presents_unique
import Theorems.hex_74.hex_c7.Thm_GlobalTheory_Cartier_SecMaps_unique
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_25.hex_d8.Thm_GlobalTheory_FlagZ_flagPt_mul
import Theorems.hex_b3.hex_79.Thm_GlobalTheory_FlagZ_flagPt_univGL
import Theorems.hex_55.hex_17.Thm_GlobalTheory_FlagZ_isProjOver_str
import Theorems.hex_6b.hex_ad.Thm_GlobalTheory_HermLB_IsArithHeight_unique
import Theorems.hex_6c.hex_90.Thm_GlobalTheory_HermLB_IsSelfInter_unique
import Theorems.hex_29.hex_46.Thm_GlobalTheory_IsHilbertPoly_unique
import Theorems.hex_2d.hex_86.Thm_GlobalTheory_ProjSpace_existsUnique_extend_of_isProjOver
import Theorems.hex_cc.hex_9f.Thm_GlobalTheory_ValIwasawa_iwasawa
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.FlagZ GlobalTheory.FlagPoly Formalism.DegreeFormula
open IsLocalRing
open GlobalTheory GlobalTheory.FlagZ
variable {ι κ : Type} [Fintype ι] [Finite κ] {N : ℕ} (a : κ → ι) (l : κ → Fin (N + 1))
namespace GlobalTheory.FlagZ
theorem _root_.solution (V K : Type) [CommRing V] [IsDomain V] [ValuationRing V] [Field K]
    [Algebra V K] [IsFractionRing V K] (s : Sp K ⟶ Sp (GLRing ι N)) (t : Sp V ⟶ Part a l)
    (w : s ≫ orbit a l = Spec.map (CommRingCat.ofHom (algebraMap V K)) ≫ t) :
    ∃ k : ι → GL (Fin N) V, t = flagPt a l k := by
  obtain ⟨ψ, rfl⟩ := Spec.map_surjective s
  let g : ι → GL (Fin N) K := fun τ => GeneralLinearGroup.map ψ.hom (univGL ι N τ)
  have hg : Spec.map ψ ≫ orbit a l = flagPt a l g := by
    rw [← flagPt_univGL]
    exact spMap_flagPt a l ψ.hom _
  choose k b hb hkb using fun τ => GlobalTheory.ValIwasawa.iwasawa V K N (g τ)
  have e : flagPt a l g = Spec.map (CommRingCat.ofHom (algebraMap V K)) ≫ flagPt a l k := by
    have : g = (fun τ => GeneralLinearGroup.map (algebraMap V K) (k τ)) * b := funext hkb
    rw [this, flagPt_mul a l _ b fun c i j h₁ h₂ => hb (a c) (h₁.trans_le h₂)]
    exact (spMap_flagPt a l (algebraMap V K) k).symm
  refine ⟨k, ?_⟩
  have hu := GlobalTheory.ProjSpace.existsUnique_extend_of_isProjOver (V := V) (K := K) (isProjOver_str a l)
    (Int.castRingHom V) (flagPt a l g) (toZ_ext _ _)
  exact hu.unique ⟨toZ_ext _ _, w.symm.trans hg⟩ ⟨toZ_ext _ _, e.symm⟩
end GlobalTheory.FlagZ
