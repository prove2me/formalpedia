-- Prove2me | Theorems.hex_3d.hex_33.Thm_GlobalTheory_TorFin_compInf_extZeroArch_self
-- name    : GlobalTheory.TorFin.compInf_extZeroArch_self
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T22:55:19.109027+00:00
-- url     : https://prove2.me/theorems/3d33d05d-2ff0-5e8f-8c96-f0897eea9cdd
-- title:
--   Tor Fin: comp Inf ext Zero Arch self
-- statement:
--   The Tor Fin construction uses the comp Inf ext Zero Arch self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchUnipotentRadicalMem.lean#L16-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchUnipotentRadicalMem.lean#L16-L25

import Mathlib
import Definitions.hex_96.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNilRad
import Definitions.hex_49.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EqPlaceIdemOfIsPrimeIdem
import Definitions.hex_71.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchUnipotentRadicalMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.TorFin
open GlobalTheory.Orb (archMat)
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.TorFin
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]

theorem GlobalTheory.TorFin.compInf_extZeroArch_self (w : InfinitePlace F) (e : w.Completion ⊗[F] E) :
    compInf F E w (extZeroArch w e) = e := by sorry
