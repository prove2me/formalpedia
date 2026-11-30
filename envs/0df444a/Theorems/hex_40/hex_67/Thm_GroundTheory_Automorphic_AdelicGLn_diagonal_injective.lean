-- Prove2me | Theorems.hex_40.hex_67.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_injective
-- name    : GroundTheory.Automorphic.AdelicGLn.diagonal_injective
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T01:04:59.449793+00:00
-- url     : https://prove2.me/theorems/40679859-5f66-47e3-a6d6-d221d8952ef5
-- title:
--   Adelic GLn: diagonal injective
-- statement:
--   The Adelic GLn construction uses the diagonal injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AdelicGLn.lean#L244-L246
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AdelicGLn.lean#L244-L246

import Mathlib
import Definitions.hex_3f.hex_95.Def_GroundTheory_GlobalFields_LocalFieldAtPlace
import Definitions.hex_47.hex_e1.Def_GroundTheory_GlobalFields_Adele_Topology
import Definitions.hex_8e.hex_4d.Def_GroundTheory_GlobalFields_Adele_Discrete
import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
import Definitions.hex_8a.hex_d7.Def_GroundTheory_AutomorphicForms_GLnLocal
import Definitions.hex_8f.hex_e4.Def_GroundTheory_AutomorphicForms_LocallyProfinite
import Definitions.hex_c1.hex_09.Def_GroundTheory_AutomorphicForms_RestrictedProductMatrix
import Definitions.hex_5c.hex_fa.Def_GroundTheory_AutomorphicForms_AdelicGLn
import Theorems.hex_8b.hex_52.Thm_GroundTheory_Global_IdeleGroup_diagonal_injective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set
open scoped NumberField.AdeleRing RestrictedProduct
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.AdelicGLn
variable (K : Type*) [Field K] [NumberField K] (n : ℕ)

theorem GroundTheory.Automorphic.AdelicGLn.diagonal_injective : Function.Injective (diagonal K n) := by sorry
