-- Prove2me | Theorems.hex_25.hex_17.Thm_UpperTheory_V_Pa_B2_epM_mul_epsPrimeEtaMatrix
-- name    : UpperTheory.V.Pa.B2.epM_mul_epsPrimeEtaMatrix
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:38:16.929263+00:00
-- url     : https://prove2.me/theorems/2517516d-658e-5dd9-bfc5-31499244c987
-- title:
--   B2: ep M mul eps Prime Eta Matrix
-- statement:
--   The B2 construction uses the ep M mul eps Prime Eta Matrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/ArchimedeanH0Cards/TranslDD.lean#L79-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/ArchimedeanH0Cards/TranslDD.lean#L79-L82

import Definitions.hex_a1.hex_2c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_EpsilonEtaMatrices_MemW1IffPattern
import Definitions.hex_80.hex_93.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ArchimedeanH0Cards_TranslDD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix UpperTheory.V.Alg UpperTheory.V.W
open UpperTheory UpperTheory.V UpperTheory.V.Pa UpperTheory.V.Pa.B2
variable {A X : Type} [CommRing A] [CommRing X] [Algebra A X] {g n : ℕ}

theorem UpperTheory.V.Pa.B2.epM_mul_epsPrimeEtaMatrix (Y P : Fin g → Matrix (Fin n) (Fin n) X) (Z) :
    DD.epM Y * mk2 P Z = mk2 (fun _ => 0) (∑ j, Y j * P j) := by sorry
