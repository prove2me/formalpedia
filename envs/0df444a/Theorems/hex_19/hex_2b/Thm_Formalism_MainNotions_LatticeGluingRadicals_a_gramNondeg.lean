-- Prove2me | Theorems.hex_19.hex_2b.Thm_Formalism_MainNotions_LatticeGluingRadicals_a_gramNondeg
-- name    : Formalism.MainNotions.LatticeGluingRadicals.a_gramNondeg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T07:16:26.78527+00:00
-- url     : https://prove2.me/theorems/192b78e4-0a6b-467e-a020-ef5217e97bd6
-- title:
--   Lattice Gluing Radicals: a gram Nondeg
-- statement:
--   The Lattice Gluing Radicals construction uses the a gram Nondeg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LatticeGluingRadicals.lean#L503-L515
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LatticeGluingRadicals.lean#L503-L515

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
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}

theorem Formalism.MainNotions.LatticeGluingRadicals.a_gramNondeg {T T' : E} (F : LFlag S r T) (F' : LFlag S r T') (hG : Gval F F' ≠ 0) :
    LinearIndependent E (Sum.elim (frame F) (frame F')) ∧
      finrank E (Submodule.span E (Set.range (Sum.elim (frame F) (frame F')))) =
        Fintype.card (Fin (r + 1) ⊕ Fin (r + 1)) ∧
      (∀ x ∈ Submodule.span E (Set.range (Sum.elim (frame F) (frame F'))),
        (∀ y ∈ Submodule.span E (Set.range (Sum.elim (frame F) (frame F'))),
          S.hT.flip y x = 0) → x = 0) ∧
      (∀ x ∈ Submodule.span E (Set.range (Sum.elim (frame F) (frame F'))),
        (∀ y ∈ Submodule.span E (Set.range (Sum.elim (frame F) (frame F'))),
          S.hT.flip x y = 0) → x = 0) := by sorry
