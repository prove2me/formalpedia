-- Prove2me | Theorems.hex_2b.hex_f4.Thm_GlobalTheory_DetOnto_sigR_mem_intAE
-- name    : GlobalTheory.DetOnto.sigR_mem_intAE
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:45:32.630758+00:00
-- url     : https://prove2.me/theorems/2bf4a4fa-9315-509e-a460-df25a4bf386e
-- title:
--   Det Onto: sig R mem int AE
-- statement:
--   The Det Onto construction uses the sig R mem int AE property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsDetRoot.lean#L13-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsDetRoot.lean#L13-L22

import Mathlib
import Definitions.hex_ae.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonalBis
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_cb.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CharacterAtDetRootCongOneOddEqOne
import Definitions.hex_bc.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitDeterminantCongruentElement
import Definitions.hex_e8.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsDetRoot
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj Formalism.IndefR.Mult
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.DetOnto

theorem GlobalTheory.DetOnto.sigR_mem_intAE (D : D7) {y : Af D.host.F ⊗[D.host.F] D.host.E} (hy : y ∈ intAE D) :
    sigR (Af D.host.F) D.sp.cm.sig y ∈ intAE D := by sorry
