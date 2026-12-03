-- Prove2me | Theorems.hex_06.hex_72.Thm_Formalism_L2_GlobalTheoryTheory_base_lattice_convention_of_hermitian
-- name    : Formalism.L2.GlobalTheoryTheory.base_lattice_convention_of_hermitian
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T05:30:25.361536+00:00
-- url     : https://prove2.me/theorems/06720434-675a-5c9c-8911-799a48ecd897
-- title:
--   Global Theory Theory: base lattice convention of hermitian
-- statement:
--   The Global Theory Theory construction uses the base lattice convention of hermitian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BaseLatticeConventionOfHermitian.lean#L79-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BaseLatticeConventionOfHermitian.lean#L79-L121

import Definitions.hex_e4.hex_88.Def_Formalism_LocalToGlobal_GlobalTheory_MemCompanion
import Definitions.hex_01.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_BaseLatticeConventionOfFlags
import Definitions.hex_f1.hex_3c.Def_Formalism_LocalToGlobal_HermitianColumns_ColsHerm
import Definitions.hex_b2.hex_4e.Def_Formalism_LocalToGlobal_GlobalTheory_BaseLatticeConventionOfHermitian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix TensorProduct NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Herm Formalism.L2.GlobalTheoryTheory.Comp NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem Formalism.L2.GlobalTheoryTheory.base_lattice_convention_of_hermitian {D : D7} (X : FullTied D) (u : D.what₂.Word) : AdmBRest D u (X.atT u).piU := by sorry
