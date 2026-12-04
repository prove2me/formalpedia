-- Prove2me | solution 1 for GlobalTheory.OrdLoc.ordIdeal_eq_bot_of_inDcr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T14:02:41.477962+00:00
-- url     : https://prove2.me/submissions/e126e113-9a34-4d31-83f5-067094bef360

import Mathlib
import Definitions.hex_7a.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_Imports
import Definitions.hex_33.hex_a1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_ExistsEps
import Definitions.hex_e8.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TriDiag
import Definitions.hex_8e.hex_da.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_OrdIdealEqBotOfCrystallineDeformation
import Theorems.hex_e1.hex_9f.Thm_GlobalTheory_OrdLoc_DcrOrd_cond_tri
import Theorems.hex_d6.hex_a9.Thm_GlobalTheory_OrdLoc_DcrOrd_cond_conj
import Theorems.hex_83.hex_f2.Thm_GlobalTheory_OrdLoc_DcrOrd_ordIdeal_eq_bot
import Theorems.hex_6e.hex_58.Thm_UpperTheory_V_Loc_ordEq
import Theorems.hex_43.hex_bc.Thm_UpperTheory_V_Loc_triDiag


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal Module UpperTheory.V.Loc UpperTheory.V.U3 UpperTheory.V.Alg IsLocalRing Polynomial Topology
open GlobalTheory.OrdLoc.DcrOrd
namespace GlobalTheory.OrdLoc
theorem _root_.solution : LocalPublishedTheorems → ∀ {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O] [IsAdicComplete (maximalIdeal O) O] (D : Dat3 l O) (E : Type) [Field E] [Algebra ℚ_[l] E] [Module.Finite ℚ_[l] E] [Algebra O E] [Algebra ℤ_[l] E] [IsScalarTower ℤ_[l] O E] [IsScalarTower ℤ_[l] ℚ_[l] E] [IsFractionRing O E] (B : Type) [CommRing B] [Algebra ℚ_[l] B] [Module.Finite ℚ_[l] B] [Algebra O B] [Algebra ℤ_[l] B] [IsScalarTower ℤ_[l] O B] [IsScalarTower ℤ_[l] ℚ_[l] B] [Algebra E B] [IsScalarTower O E B] [IsScalarTower ℚ_[l] E B] (π : B →ₐ[E] E) (hπ : ∀ a, π a = 0 → IsNilpotent a) (r : GQ l →* GG 3 B), D.InDcr (π : B →+* E) r → GlobalTheory.OrdLoc.ordIdeal D r = ⊥ := by
  intro hL l _ O _ _ _ _ _ _ _ D E _ _ _ _ _ _ _ _ B _ _ _ _ _ _ _ _ _ _ π hπ r hr
  obtain ⟨u, m, hu, -, -, rfl⟩ := (ordEq hL D E B π hπ r).1 hr
  exact ordIdeal_eq_bot D _ (cond_conj _ _ u (fun s hs => (hu.mult s).trans (D.η_unr s hs)) m
    (cond_tri _ _ u hu.tri (triDiag D E B π hπ u hu)))
end GlobalTheory.OrdLoc
