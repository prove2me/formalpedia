-- Prove2me | solution 1 for GlobalTheory.EtaleSub.map_injective_of_tie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:43:48.850952+00:00
-- url     : https://prove2.me/submissions/9b389861-adcf-4a58-b1f4-87c66bb9a109

import Mathlib
import Definitions.hex_94.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExactOfTieLattice
import Definitions.hex_42.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusSubOneWittTensorLatticeSurjectiveFixed
import Definitions.hex_32.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAlgClosedTiltFieldAndValuationRing
import Definitions.hex_9a.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSubOfMemSpan
import Definitions.hex_79.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FaithfullyFlatOfTie
import Theorems.hex_57.hex_7a.Thm_P2M_GlobalTheory_EtaleExact_jD_map__a5a71ac458de


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.EtaleExact TensorProduct
open GlobalTheory GlobalTheory.EtaleSub
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {W : LocWach PD LL O v n} {RA RW : Type} [CommRing RA] [CommRing RW] [Algebra O RA]
    [Algebra O RW] {inclR : RA →ₐ[O] RW} {φR : RW →ₐ[O] RW} {gR : G → (RW →ₐ[O] RW)} {πA : RA}
    (E : EtTie W RA RW inclR φR gR πA)
include E
namespace GlobalTheory.EtaleSub
theorem _root_.solution (hfl : Module.Flat O RW) {T' T : LocLat G Qp LL O}
    (ι : LatHom T'.L T.L) (hι : Function.Injective ι.f) : Function.Injective (W.map ι) := by
  have h1 : Function.Injective (latMap ι) := fun x y hxy =>
    Subtype.ext (hι (congrArg Subtype.val hxy))
  have h2 : Function.Injective ((latMap ι).baseChange RW) :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := RW) (latMap ι) h1
  intro x y hxy
  refine E.jD_inj T' (h2 ?_)
  rw [← jD_map', ← jD_map', hxy]
end GlobalTheory.EtaleSub
