-- Prove2me | solution 1 for GlobalTheory.T.exists_dualLattice_pairing_eq_inv_uniformizer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T22:56:25.937737+00:00
-- url     : https://prove2.me/submissions/aa40bef5-a3b7-4edf-8659-70b2df0842fa

import Mathlib
import Definitions.hex_b4.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDualLatticePairingEqInvUniformizer
import Mathlib
import Definitions.hex_09.hex_e1.Def_Formalism_WachLatticeTwists_LatticeDualFibres_FibreDualStable
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_30.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FactorMemCocyclesPowQuot
import Definitions.hex_39.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDualLatticePairingEqInvUniformizerStatement
import Theorems.hex_cd.hex_74.Thm_GlobalTheory_LocDualInt_exists_dual_pairKO_eq_inv_unif


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.RepresentationBoundsCohomology.LOC ReciprocityTheory.Gal GlobalTheory.LocDualInt
open Formalism.NG (KO)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [TopologicalSpace O] [TopologicalSpace (FractionRing O)] [IsTopologicalAddGroup (FractionRing O)] [ContinuousSMul O (FractionRing O)] {VT VT' : Type} [AddCommGroup VT] [Module O VT] [TopologicalSpace VT] [IsTopologicalAddGroup VT] [ContinuousSMul O VT] [Module (FractionRing O) VT] [IsScalarTower O (FractionRing O) VT] [AddCommGroup VT'] [Module O VT'] [TopologicalSpace VT'] [IsTopologicalAddGroup VT'] [ContinuousSMul O VT'] {G : Type} [Group G] [TopologicalSpace G] (D : LatData O G VT VT'), IsLatticeIn D.T → PerfectRight D.bT → ∀ ϖ : O, Irreducible ϖ → ∀ x : VT ⧸ D.T, x ≠ 0 → ∃ f : ↥D.T', pairKO D.bT D.T x f = toKO O ((algebraMap O (FractionRing O) ϖ)⁻¹) := by
  first | exact @GlobalTheory.LocDualInt.exists_dual_pairKO_eq_inv_unif | exact GlobalTheory.LocDualInt.exists_dual_pairKO_eq_inv_unif | (intros; apply GlobalTheory.LocDualInt.exists_dual_pairKO_eq_inv_unif <;> assumption)
end _root_.GlobalTheory.T
