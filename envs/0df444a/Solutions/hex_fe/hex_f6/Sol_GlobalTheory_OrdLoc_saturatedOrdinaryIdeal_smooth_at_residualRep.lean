-- Prove2me | solution 1 for GlobalTheory.OrdLoc.saturatedOrdinaryIdeal_smooth_at_residualRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:01:01.276545+00:00
-- url     : https://prove2.me/submissions/d2d7b529-0eaa-43d9-9e35-f6806fe2cbe7

import Mathlib
import Definitions.hex_7a.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_Imports
import Definitions.hex_e0.hex_d2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_SaturatedOrdinaryIdealCutsOutCrystallineLocusStatement
import Definitions.hex_ef.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_UnramifiedLiftDeformation
import Definitions.hex_24.hex_8b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_CrLift
import Definitions.hex_6d.hex_82.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_SmoothCompl
import Definitions.hex_8d.hex_37.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsTypeAndIsLocallyCrystallineRz
import Definitions.hex_fa.hex_0a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_PtCont
import Definitions.hex_ba.hex_2a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_UnivEx
import Definitions.hex_b7.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_OrdinaryLocusIdealLeKerOfIsBasePoint
import Theorems.hex_60.hex_f8.Thm_GlobalTheory_OrdLoc_SmoothPushforward_le_ker
import Theorems.hex_1d.hex_10.Thm_GlobalTheory_OrdLoc_SmoothPushforward_smooth
import Theorems.hex_58.hex_40.Thm_Formalism_HC_An_Induces_unique
import Theorems.hex_4f.hex_4e.Thm_GlobalTheory_ExpImage_Lifts_unique
import Theorems.hex_2d.hex_f1.Thm_GlobalTheory_MemLoc_CrisUnique_unique
import Theorems.hex_dc.hex_87.Thm_GlobalTheory_T_saturatedOrdinaryIdeal_cuts_out_crystalline_locus
import Theorems.hex_1d.hex_da.Thm_UpperTheory_V_Loc_univEx


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal Module UpperTheory.V.Loc UpperTheory.V.U3 UpperTheory.V.Alg IsLocalRing Polynomial Topology
namespace GlobalTheory.OrdLoc
theorem _root_.solution : LocalPublishedTheorems → ∀ {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O] [IsAdicComplete (maximalIdeal O) O] (D : Dat3 l O) (U : D.Univ) (E : Type) [Field E] [Algebra ℚ_[l] E] [Module.Finite ℚ_[l] E] [Algebra O E] [Algebra ℤ_[l] E] [IsScalarTower ℤ_[l] O E] [IsScalarTower ℤ_[l] ℚ_[l] E] [IsFractionRing O E] (x : U.R →ₐ[O] O), IsBase D.η D.Ψ U.r.hom x → GlobalTheory.OrdLoc.IY D U ≤ RingHom.ker x ∧ ∃ (n : ℕ) (P : Ideal U.R) (φ : U.R →ₐ[O] MvPowerSeries (Fin n) E), UpperTheory.V.Loc.IsCompl P x φ ∧ GlobalTheory.OrdLoc.IY D U ≤ P ∧ (∃ y, x y ≠ 0 ∧ ∀ a ∈ P, y * a ∈ GlobalTheory.OrdLoc.IY D U) ∧ P = GlobalTheory.OrdLoc.It D U ∧ GlobalTheory.OrdLoc.primesAt0 D U = {P} ∧ ringKrullDim (U.R ⧸ P) = (n + 1 : ℕ) := by
  intro hL l _ O _ _ _ _ _ _ _ D U E _ _ _ _ _ _ _ _ x hx
  obtain ⟨hPC, hCP⟩ := GlobalTheory.T.saturatedOrdinaryIdeal_cuts_out_crystalline_locus hL D U
  refine ⟨GlobalTheory.OrdLoc.SmoothPushforward.le_ker D U E x hx _ hCP, ?_⟩
  obtain ⟨n, P, φ, hφ, hIP, hy, hQ, hP, hdim⟩ := GlobalTheory.OrdLoc.SmoothPushforward.smooth D U E x hx _ hPC hCP hL
  have h0 : GlobalTheory.OrdLoc.primesAt0 D U = {P} := by
    ext Q
    constructor
    · rintro ⟨h1, h2⟩
      exact (hQ Q h1).1 (h2 x hx)
    · rintro rfl
      refine ⟨hP, fun x' hx' => ?_⟩
      rw [(univEx D U).unique hx' hx]
      exact (hQ _ hP).2 rfl
  have hIt : GlobalTheory.OrdLoc.It D U = P := by rw [GlobalTheory.OrdLoc.It, h0, sInf_singleton]
  exact ⟨n, P, φ, hφ, hIP, hy, hIt.symm, h0, hdim⟩
end GlobalTheory.OrdLoc
