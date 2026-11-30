-- Prove2me | Theorems.hex_3c.hex_42.Thm_Formalism_InvariantFactorPaths_ColumnFamilies_qc_evGL_alg
-- name    : Formalism.InvariantFactorPaths.ColumnFamilies.qc_evGL_alg
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-22T21:24:53.725238+00:00
-- url     : https://prove2.me/theorems/3c4209b5-9987-428c-9dac-522ebdb49116
-- title:
--   Column Families: qc ev GL alg
-- statement:
--   The Column Families construction uses the qc ev GL alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/DualWeylCoordinates/DualWeylProofs/QcEvGLDetUZpow.lean#L130-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/DualWeylCoordinates/DualWeylProofs/QcEvGLDetUZpow.lean#L130-L133

import Definitions.hex_0e.hex_ee.Def_Formalism_ThetaLogCoordinates_DualWeylCoordinates_StatementA
import Definitions.hex_78.hex_7e.Def_Formalism_ThetaLogCoordinates_DualWeylCoordinates_StatementC
import Definitions.hex_d9.hex_c8.Def_Formalism_ThetaLogCoordinates_DualWeylCoordinates_DualWeylProofs_QcEvGLDetUZpow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.ColumnFamilies

theorem Formalism.InvariantFactorPaths.ColumnFamilies.qc_evGL_alg {n : ℕ} {R : Type} [CommRing R] (g : GL (Fin n) R) (P : MvPolynomial (Fin n × Fin n) ℤ) :
    evGL g (algebraMap _ (GLCoord ℤ n) P) =
      MvPolynomial.eval₂Hom (Int.castRingHom R) (fun ab : Fin n × Fin n => g.val ab.1 ab.2) P := by sorry
