-- Prove2me | solution 1 for Formalism.MainNotions.N.KDim.rank_invariants_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T18:43:44.369611+00:00
-- url     : https://prove2.me/submissions/bae81d5b-e9c5-4fe8-8570-2271e7445de6

import Definitions.hex_8a.hex_7d.Def_Formalism_AdmissibleDesigns_FiniteClassesContinuousLattice
import Definitions.hex_49.hex_2d.Def_Formalism_WeaklyAdmissibleFiltrations_PhtGalois
import Definitions.hex_cd.hex_be.Def_Formalism_AdmissibleDesigns_CohomZeroEquivContinuous

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KDim
open Formalism.MainNotions.N.KHf
variable {O : Type} [CommRing O] [IsDomain O] {LL : Type} [Field LL] [TopologicalSpace LL]
  (e : FractionRing O ≃+* LL) {Qp : Type} [Field Qp] [Algebra Qp LL]
  {Γ G : Type} [Group Γ] [Group G] [TopologicalSpace G] {K₀ Kk B BdR : Type} [Field K₀] [Field Kk]
    [Algebra Qp K₀] [Algebra Qp Kk] [Algebra K₀ Kk] [IsScalarTower Qp K₀ Kk]
    [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra Kk BdR] [IsScalarTower Qp Kk BdR]
    [IsScalarTower K₀ Kk BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ Kk B BdR) (ι : G →* Γ)
  {V : Type} [AddCommGroup V] [Module (FractionRing O) V] [Module O V] [IsScalarTower O (FractionRing O) V]
  (ρ : Representation O Γ V)
variable {ι} (hι : Function.Bijective ι)
include hι
namespace Formalism.MainNotions.N.KDim
theorem _root_.solution :
    Module.rank (FractionRing O) ↥(LinearMap.ker (cobK ρ)) = Module.rank LL ↥(H0V (repL e ρ ι)) :=
  rank_eq_of_equiv_equiv e (cohomZeroEquivContinuous e ρ hι) e.bijective (fun k v => by
    apply Subtype.ext
    show k • (v.1 : V) = e.symm (e k) • (v.1 : V)
    rw [RingEquiv.symm_apply_apply])
end Formalism.MainNotions.N.KDim
