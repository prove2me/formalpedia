-- Prove2me | Theorems.hex_1f.hex_cb.Thm_GlobalTheory_BddAdeleRing_exists_subring_eq_bdd
-- name    : GlobalTheory.BddAdeleRing.exists_subring_eq_bdd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:42:03.327422+00:00
-- url     : https://prove2.me/theorems/1fcbafc1-df48-5f5b-840d-c25cc3304a3c
-- title:
--   Bdd Adele Ring: exists subring eq bdd
-- statement:
--   The Bdd Adele Ring construction uses the exists subring eq bdd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundedAdelesSubring.lean#L76-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundedAdelesSubring.lean#L76-L78

import Mathlib
import Definitions.hex_cf.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisZero
import Definitions.hex_e7.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedAdelesSubring
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.QhtUnip
noncomputable section
open GlobalTheory GlobalTheory.BddAdeleRing
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.BddAdeleRing.exists_subring_eq_bdd (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (ι : Type) : ∃ R : Subring (ι → AE F E), (R : Set (ι → AE F E)) = Bdd F E ι := by sorry
