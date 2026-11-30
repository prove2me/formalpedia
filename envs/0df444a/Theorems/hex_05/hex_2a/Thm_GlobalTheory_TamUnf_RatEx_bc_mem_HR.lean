-- Prove2me | Theorems.hex_05.hex_2a.Thm_GlobalTheory_TamUnf_RatEx_bc_mem_HR
-- name    : GlobalTheory.TamUnf.RatEx.bc_mem_HR
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:44:40.034563+00:00
-- url     : https://prove2.me/theorems/052ac476-a134-5628-bee9-be2adfbfecac
-- title:
--   Rat Ex: bc mem HR
-- statement:
--   The Rat Ex construction uses the bc mem HR property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRationalSpecialUnitary.lean#L37-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRationalSpecialUnitary.lean#L37-L48

import Mathlib
import Definitions.hex_e8.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarProd
import Definitions.hex_f3.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SignatureUnitaryLatticeFamily
import Definitions.hex_23.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalSpecialUnitary
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Filter Topology
open scoped TensorProduct ENNReal
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdLat GlobalTheory.Published GlobalTheory.TamUnf
noncomputable section
open GlobalTheory GlobalTheory.TamUnf GlobalTheory.TamUnf.RatEx
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]

theorem GlobalTheory.TamUnf.RatEx.bc_mem_HR (R : Type) [CommRing R] [Algebra F R] (σ : E →ₐ[F] E) {M : ℕ}
    {J : Matrix (Fin M) (Fin M) E} {u : GL (Fin M) E} (hu : u ∈ Formalism.UG.UJ (σ : E →+* E) J) :
    Formalism.UG.bc (inclR R) u ∈ HR R σ J := by sorry
