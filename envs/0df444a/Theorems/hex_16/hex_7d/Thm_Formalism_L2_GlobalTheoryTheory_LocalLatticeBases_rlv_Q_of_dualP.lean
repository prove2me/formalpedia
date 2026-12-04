-- Prove2me | Theorems.hex_16.hex_7d.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_rlv_Q_of_dualP
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.rlv_Q_of_dualP
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T16:45:30.777255+00:00
-- url     : https://prove2.me/theorems/167d01fb-14a3-5ac0-a4e2-007563f0daa1
-- title:
--   Local Lattice Bases: rlv Q of dual P
-- statement:
--   The Local Lattice Bases construction uses the rlv Q of dual P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PRLocW.lean#L152-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PRLocW.lean#L152-L182

import Definitions.hex_6d.hex_12.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PRLocV
import Definitions.hex_4e.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_BaseLatticeSelfDual
import Definitions.hex_cf.hex_79.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocBases
import Definitions.hex_81.hex_c8.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PRLocW
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
variable {D : D7} {u : D.what₂.Word}
set_option maxHeartbeats 2000000

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.rlv_Q_of_dualP (Tf : FormsTied D u) (i : ℕ) (hi : i ≤ D.R.m) (v : (D.mem u).A.vT) (c c2 : (D.mem u).C.cls i)
    (g : GL (Fin (D.R.N i)) D.host.E) (hgU : g ∈ UJ (sigD D : D.host.E →+* D.host.E) (gramN D i hi))
    (hPd : Formalism.HermitianLatticesTheory.localization₂ (Tf.atT.Pv v) (mulLat (g : Matrix _ _ D.host.E) (Ld D u i hi c2)) =
      Formalism.HermitianLatticesTheory.localization₂ (Tf.atT.Pv v) (Ld D u i hi c)) :
    Formalism.HermitianLatticesTheory.localization₂ (rlvQ Tf.atT v) (mulLat (g : Matrix _ _ D.host.E) (clsCrd D u i hi c2)) =
      Formalism.HermitianLatticesTheory.localization₂ (rlvQ Tf.atT v) (clsCrd D u i hi c) := by sorry
