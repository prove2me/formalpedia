-- Prove2me | Theorems.hex_1c.hex_f1.Thm_P2M_GlobalTheory_Present_Pres_j____301fe63d1db3
-- name    : P2M_GlobalTheory_Present_Pres_j____301fe63d1db3
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:58:15.416596+00:00
-- url     : https://prove2.me/theorems/1cf1b86e-2afd-5b62-8b4f-19816ac1f01c
-- title:
--   P2 M Global Theory Present Pres j    301fe63d1db3: P2 M Global Theory Present Pres j    301fe63d1db3
-- statement:
--   The P2 M Global Theory Present Pres j    301fe63d1db3 construction uses the P2 M Global Theory Present Pres j    301fe63d1db3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/ExistsPresOfRealD.lean#L27-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/ExistsPresOfRealD.lean#L27-L29

import Mathlib
import Definitions.hex_2c.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JSmul
import Definitions.hex_d2.hex_80.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsResCharP
import Definitions.hex_b6.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsPresOfRealD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Present
open scoped LaurentSeries PowerSeries
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n₀ : ℕ}
    (W : LocWach PD LL O v n₀) {k : Type} [Field k] [Algebra O k]
variable {W} {l n : ℕ} {R : RingPG k l} {F : DFun R n G} {ι : k⸨X⸩ →ₐ[k] k⸨X⸩} {τ : ZMod n → ZMod n₀} {γ : W.Gam}

theorem P2M_GlobalTheory_Present_Pres_j____301fe63d1db3 (p : Pres W F ι τ γ) {T A q} (h : Onto T A q) (i : ZMod n) (x : ↥(DΔ W T)) :
    p.j T A q i ⟨W.φD T x, φ_mem W T x⟩ = (F.D A).φ i (p.j T A q (i - 1) x) := by sorry

alias «GlobalTheory».«Present».«Pres».«j_φ'» := P2M_GlobalTheory_Present_Pres_j____301fe63d1db3
