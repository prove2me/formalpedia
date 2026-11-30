-- Prove2me | Theorems.hex_1f.hex_b4.Thm_GlobalTheory_T_exists_ideleClassGroupHom_open_kernel
-- name    : GlobalTheory.T.exists_ideleClassGroupHom_open_kernel
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:29:43.986409+00:00
-- url     : https://prove2.me/theorems/1fb4274a-1da7-5dab-b0de-1303fbd0ce36
-- title:
--   T: exists idele Class Group Hom open kernel
-- statement:
--   The T construction uses the exists idele Class Group Hom open kernel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsIdeleClassGroupHomOpenKernelStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsIdeleClassGroupHomOpenKernelStatement.lean#L7-L8

import Mathlib
import Definitions.hex_f2.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIdeleClassGroupHomOpenKernel
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_8d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIndexUnitIdlSup
import Definitions.hex_70.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIdeleClassGroupHomOpenKernelStatement
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host GlobalTheory.HeckeGal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_ideleClassGroupHom_open_kernel : ∀ (E : Type) [Field E] [NumberField E], ∃ cl : Ideles E →* ClassGroup (𝓞 E), IsOpen (cl.ker : Set (Ideles E)) ∧ (diagUnits E).range ⊔ infConn E ≤ cl.ker ∧ (∀ (v : HeightOneSpectrum (𝓞 E)) x, IsUnitAt v x → cl (localIdele E v x) = 1) ∧ ∀ (v : HeightOneSpectrum (𝓞 E)) x, IsUnifAt v x → cl (localIdele E v x) = ClassGroup.mk0 ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩ := by sorry
