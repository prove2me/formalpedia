-- Prove2me | Theorems.hex_15.hex_b5.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_dual_class_lattice_eq_global
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.dual_class_lattice_eq_global
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T19:17:44.024956+00:00
-- url     : https://prove2.me/theorems/15b5aa6b-f782-5538-970c-9f526892087d
-- title:
--   S0: dual class lattice eq global
-- statement:
--   The S0 construction uses the dual class lattice eq global property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/DiagonalSlopes/StabiliserOfLocalTransport.lean#L58-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/DiagonalSlopes/StabiliserOfLocalTransport.lean#L58-L80

import Definitions.hex_0f.hex_f0.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PKerAtP
import Definitions.hex_34.hex_27.Def_Formalism_LocalToGlobal_GroupLattices_DownNaturalLevelZero
import Definitions.hex_8b.hex_18.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_StabiliserOfLocalTransport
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
open NumberField Ideal IsDedekindDomain
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
open Formalism.BasicNotions Formalism.L2.Forms Matrix Formalism.UG Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
variable {D : D7} {u : D.what₂.Word} {i : ℕ} {hi : i ≤ D.R.m}
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.dual_class_lattice_eq_global (K : ClsTied u i hi) (c : (D.mem u).C.cls i) :
    Ld D u i hi c = Formalism.UG.CS.globLat (K.y c).1
      (Formalism.L2.GlobalTheoryTheory.Comp.dl (sigD D) (gramN D i hi) K.lev.Lb) := by sorry
