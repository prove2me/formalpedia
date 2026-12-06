-- Prove2me | Theorems.hex_1c.hex_07.Thm_GlobalTheory_DiscGauss_root_pow
-- name    : GlobalTheory.DiscGauss.root_pow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T20:13:05.330523+00:00
-- url     : https://prove2.me/theorems/1c07cb96-989b-5f11-8ec2-1dcb9e2d153c
-- title:
--   Disc Gauss: root pow
-- statement:
--   The Disc Gauss construction uses the root pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsGaussNormAinfDisc.lean#L85-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsGaussNormAinfDisc.lean#L85-L91

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_3b.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaussNormExtensionAcris
import Definitions.hex_32.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAlgClosedTiltFieldAndValuationRing
import Definitions.hex_af.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinFlatRadiusIdealFactsStatement
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_f1.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaussNormAinfDisc
import Theorems.hex_b0.hex_cd.Thm_GlobalTheory_WittGauss_root_pow
import Theorems.hex_37.hex_10.Thm_ReciprocityTheory_PGsh_Ainf_root_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
open GlobalTheory GlobalTheory.DiscGauss

theorem GlobalTheory.DiscGauss.root_pow (l : ℕ) [Fact l.Prime] {R : Type} [CommRing R] [CharP R l] [PerfectRing R l] (i : ℕ) (w : R) :
    ((_root_.frobeniusEquiv R l).symm ^ i) w ^ l ^ i = w := by sorry
