-- Prove2me | Theorems.hex_27.hex_2e.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_split
-- name    : Formalism.MainNotions.LatticeGluingRadicals.d_split
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:47:28.252123+00:00
-- url     : https://prove2.me/theorems/272e538b-2c23-5b69-b3aa-c02217431431
-- title:
--   Lattice Gluing Radicals: d split
-- statement:
--   The Lattice Gluing Radicals construction uses the d split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LatticeGluingRadicals.lean#L3015-L3039
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LatticeGluingRadicals.lean#L3015-L3039

import Mathlib
import Definitions.hex_42.hex_45.Def_Formalism_GelfandTransference_HadamardGelfand_Hadamard
import Definitions.hex_82.hex_fc.Def_Formalism_FlagUnipotentLattices_SignaturePreservingEntryNorms
import Definitions.hex_4e.hex_c6.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualBasic
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_e3.hex_58.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualOrthSum
import Definitions.hex_78.hex_6c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IndexBasic
import Definitions.hex_8b.hex_79.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocBasic
import Definitions.hex_d7.hex_ae.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobalAssemblyOfStatements
import Definitions.hex_cd.hex_88.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GluingLemmasAndTheorems
import Definitions.hex_6e.hex_dc.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureConjugationInvariant
import Definitions.hex_95.hex_82.Def_Formalism_SharpRestriction_CuspSpanNormBounds_JExistsNatSmulMemL
import Definitions.hex_09.hex_db.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MExistsNatSmulMem
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LatticeGluingRadicals
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {Λ : Formalism.MainNotions.S.UnitaryVolumeMass.Lt D} {T T' : ℕ}

theorem Formalism.MainNotions.LatticeGluingRadicals.d_split {F : Formalism.MainNotions.S.UnitaryVolumeMass.Fl D T} {F' : Formalism.MainNotions.S.UnitaryVolumeMass.Fl D T'} (h2 : Formalism.MainNotions.S.UnitaryVolumeMass.Lem2 D Λ T T' F F')
    (τ : D.host.E →+* ℂ) {y y' : (hS D).V} (hy : y ∈ Ylift Λ F F') (hy' : y' ∈ Ylift' Λ F F')
    {al al' : D.host.E} (h : SgRel F F' y y' al al') :
    ∃ a₁ a₁' a₂ a₂' : D.host.E, al = a₁ + a₂ ∧ al' = a₁' + a₂' ∧
      (T : ℝ) * ‖τ a₁‖ ^ 2 = chSh T T' F F' τ ^ 2 * nrm (hS D) τ y ∧
      (T' : ℝ) * ‖τ a₁'‖ ^ 2 = invSh T T' F F' τ ^ 2 * nrm (hS D) τ y ∧
      (T : ℝ) * ‖τ a₂‖ ^ 2 = invSh T T' F F' τ ^ 2 * nrm (hS D) τ y' ∧
      (T' : ℝ) * ‖τ a₂'‖ ^ 2 = chSh T T' F F' τ ^ 2 * nrm (hS D) τ y' ∧
      nrm (hS D) τ y = (T : ℝ) * ‖τ a₁‖ ^ 2 - (T' : ℝ) * ‖τ a₁'‖ ^ 2 ∧
      - nrm (hS D) τ y' = (T : ℝ) * ‖τ a₂‖ ^ 2 - (T' : ℝ) * ‖τ a₂'‖ ^ 2 := by sorry
