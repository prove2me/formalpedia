-- Prove2me | Theorems.hex_0a.hex_2c.Thm_P2M_GlobalTheory_NL_SatPhiSpan_Qpow_mem__span_satM_8f8bbcc40559
-- name    : P2M_GlobalTheory_NL_SatPhiSpan_Qpow_mem__span_satM_8f8bbcc40559
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:42:57.929868+00:00
-- url     : https://prove2.me/theorems/0a2c488b-bc89-52d9-8afb-77d0732994f5
-- title:
--   P2 M Global Theory NL Sat Phi Span Qpow mem  span sat M 8f8bbcc40559: P2 M Global Theory NL Sat Phi Span Qpow mem  span sat M 8f8bbcc40559
-- statement:
--   The P2 M Global Theory NL Sat Phi Span Qpow mem  span sat M 8f8bbcc40559 construction uses the P2 M Global Theory NL Sat Phi Span Qpow mem  span sat M 8f8bbcc40559 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachSaturationQPowerMemFrobeniusSpan.lean#L206-L263
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachSaturationQPowerMemFrobeniusSpan.lean#L206-L263

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_78.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSatMOfSmul
import Definitions.hex_aa.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachSaturationQPowerMemFrobeniusSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.SatPhiSpan
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices GlobalTheory.NL.Coker
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)
variable {W}

theorem P2M_GlobalTheory_NL_SatPhiSpan_Qpow_mem__span_satM_8f8bbcc40559 {T₁ T₂ : LocLat G Qp LL O} (l : ℕ) (hpl : PD.p = l)
    (htf : ∀ (k : ℕ) (a : LetA O n), ((PD.p : ℕ) : LetA O n) ^ k * a = 0 → a = 0)
    (π : LatHom T₁.L T₂.L) (hc₁ : IsCrys PD T₁.ρ) (hc₂ : IsCrys PD T₂.ρ)
    (hfree : FreeA W T₂ (satM l ((W.N T₁).map (mapA W π)) (W.N T₂)))
    (hbc : IsBaseChange W.EE (satM l ((W.N T₁).map (mapA W π)) (W.N T₂)).subtype) :
    ∀ y ∈ satM l ((W.N T₁).map (mapA W π)) (W.N T₂), ∃ k : ℕ,
      W.Q ^ k • y ∈ φspan W T₂ (satM l ((W.N T₁).map (mapA W π)) (W.N T₂)) := by sorry

alias «GlobalTheory».«NL».«SatPhiSpan».«Qpow_mem_φspan_satM» := P2M_GlobalTheory_NL_SatPhiSpan_Qpow_mem__span_satM_8f8bbcc40559
