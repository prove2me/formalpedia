-- Prove2me | solution 1 for Formalism.MainNotions.N.KHf.finZ_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:43:47.74619+00:00
-- url     : https://prove2.me/submissions/f2494e60-0bc1-4c6c-aa00-2697cfd0a984

import Definitions.hex_90.hex_e4.Def_Formalism_AdmissibleDesigns_NonemptyPl
import Definitions.hex_ba.hex_f2.Def_Formalism_WeaklyAdmissibleFiltrations_CrystallineStableLifts_Galois
import Definitions.hex_8a.hex_7d.Def_Formalism_AdmissibleDesigns_FiniteClassesContinuousLattice
import Theorems.hex_4d.hex_46.Thm_Formalism_MainNotions_N_KHf_trL_cont
import Theorems.hex_36.hex_1e.Thm_Formalism_WeaklyAdmissibleFiltrations_cocyclesFunctorial_holds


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
set_option linter.style.haveILetI false
open Formalism.BasicNotions Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KHf
open Module TensorProduct Formalism.WeaklyAdmissibleFiltrations
variable {O : Type} [CommRing O] [IsDomain O] {LL : Type} [Field LL] (e : FractionRing O ≃+* LL)
variable {V : Type} [AddCommGroup V] [Module (FractionRing O) V]
variable {Qp : Type} [Field Qp] [Algebra Qp LL]
variable [TopologicalSpace LL]
variable [Module O V] [IsScalarTower O (FractionRing O) V]
  {W : Type} [AddCommGroup W] [Module (FractionRing O) W] [Module O W] [IsScalarTower O (FractionRing O) W]
variable {Γ G : Type} [Group Γ] [Group G]
variable [TopologicalSpace G] {K₀ Kk B BdR : Type} [Field K₀] [Field Kk]
    [Algebra Qp K₀] [Algebra Qp Kk] [Algebra K₀ Kk] [IsScalarTower Qp K₀ Kk]
    [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra Kk BdR] [IsScalarTower Qp Kk BdR]
    [IsScalarTower K₀ Kk BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ Kk B BdR)
namespace Formalism.MainNotions.N.KHf
theorem _root_.solution (ρ : Representation O Γ V) (ρ' : Representation O Γ W) (ι : G →* Γ) (f : V →ₗ[O] W)
    (hf : ∀ g v, f (ρ g v) = ρ' g (f v)) (c : Γ → V) (hc : c ∈ finZ e PD ρ ι) :
    (fun g => f (c g)) ∈ finZ e PD ρ' ι :=
  (cocyclesFunctorial_holds G Qp K₀ Kk B BdR PD LL (TrV e V) (TrV e W) (repL e ρ ι) (repL e ρ' ι) (trL e f)
    (trL_cont e f) (fun g v => hf (ι g) v) _).2 hc
end Formalism.MainNotions.N.KHf
