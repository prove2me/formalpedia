-- Prove2me | solution 1 for UpperTheory.relIndex_stabilizer_order_level_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:44:22.610676+00:00
-- url     : https://prove2.me/submissions/c3b78934-3621-4578-8051-14f84dd2e133

import Definitions.hex_3f.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_FixedPointCriteria_Cond
import Definitions.hex_84.hex_92.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_RelIndexStabilizerOrderLevelZero
import Theorems.hex_92.hex_e6.Thm_UpperTheory_V_Z_Sym_Loc_PK_Gen1_span
import Theorems.hex_55.hex_9a.Thm_UpperTheory_V_Z_Sym_Loc_PK_ml_Mx


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open QuadraticAlgebra UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Loc.PK
namespace UpperTheory
theorem _root_.solution :
    ∀ (O K : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] (Δ τ : K), IsLoc O Δ → τ ^ 2 - 4 ≠ 0 → ∀ (π : O) (n : ℕ) (e : Oˣ) (h : O) (x : Etau K τ), Cond π n e h x → (Hu O (yy π 0 x)).relIndex (Gu O τ) = 1 := by
  intro O K _ _ _ _ _ Δ τ L hD π n e h x hc
  have hy : yy π 0 x = x := by simp [yy]
  have hO : Ord O (yy π 0 x) = Mx O τ := by
    rw [hy, Gen1.span L hc.gen]
    rfl
  rw [Subgroup.relIndex_eq_one]
  intro u hu
  show PS.ml u (Ord O (yy π 0 x)) = Ord O (yy π 0 x)
  rw [hO]
  exact ml_Mx hu.1 hu.2
end UpperTheory
