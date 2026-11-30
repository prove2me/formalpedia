-- Prove2me | Theorems.hex_3f.hex_cf.Thm_P2M_GlobalTheory_Present_RedLat_smul_mem_D__ab6cb0c6965f
-- name    : P2M_GlobalTheory_Present_RedLat_smul_mem_D__ab6cb0c6965f
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:14:04.111461+00:00
-- url     : https://prove2.me/theorems/3fcf5edd-a241-5a1e-8fa1-301f43412b3e
-- title:
--   P2 M Global Theory Present Red Lat smul mem D  ab6cb0c6965f: P2 M Global Theory Present Red Lat smul mem D  ab6cb0c6965f
-- statement:
--   The P2 M Global Theory Present Red Lat smul mem D  ab6cb0c6965f construction uses the P2 M Global Theory Present Red Lat smul mem D  ab6cb0c6965f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachDeltaInvariantsReductionIsLattice.lean#L61-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachDeltaInvariantsReductionIsLattice.lean#L61-L67

import Mathlib
import Definitions.hex_2c.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JSmul
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_41.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GammaActionReductionStatement
import Definitions.hex_84.hex_46.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachDeltaInvariantsReductionIsLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Present GlobalTheory.Present.RedLat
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

theorem P2M_GlobalTheory_Present_RedLat_smul_mem_D__ab6cb0c6965f (T : LocLat G Qp LL O) {a : LetA O n₀} (ha : ∀ i, ∀ δ ∈ W.DelF, W.γ₀ δ (a i) = a i)
    {x : W.DD T} (hx : x ∈ DΔ W T) : a • x ∈ DΔ W T := by sorry

alias «GlobalTheory».«Present».«RedLat».«smul_mem_DΔ» := P2M_GlobalTheory_Present_RedLat_smul_mem_D__ab6cb0c6965f
