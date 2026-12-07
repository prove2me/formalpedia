-- Prove2me | Theorems.hex_28.hex_8f.Thm_GlobalTheory_ThKLevelLat_vecMulVec_mem
-- name    : GlobalTheory.ThKLevelLat.vecMulVec_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:47:10.309107+00:00
-- url     : https://prove2.me/theorems/288f3f86-ce8c-5314-82f9-79c714ef6e8f
-- title:
--   Th KLevel Lat: vec Mul Vec mem
-- statement:
--   The Th KLevel Lat construction uses the vec Mul Vec mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeLevelPreservesLattice.lean#L29-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeLevelPreservesLattice.lean#L29-L44

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_69.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemFinPt
import Definitions.hex_03.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncMatTranspose
import Definitions.hex_f8.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLatLevel
import Definitions.hex_86.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeLevelPreservesLattice
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open scoped Matrix
open GlobalTheory GlobalTheory.ThKLevelLat
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n d : ℕ}
omit [NumberField E]

theorem GlobalTheory.ThKLevelLat.vecMulVec_mem (V : Spc F E n) (W : Spc F E d) (w : Pl F) {x : Fin n → E} (hx : x ∈ V.L) :
    ∀ z ∈ GlobalTheory.InertSph.latAt W w, Matrix.vecMulVec (fun i => inclR (AF F) (x i)) z ∈ latAtV V W w := by sorry
