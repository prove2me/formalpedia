-- Prove2me | Theorems.hex_31.hex_b5.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_step1
-- name    : Formalism.MainNotions.LatticeGluingRadicals.d_step1
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:14:02.144446+00:00
-- url     : https://prove2.me/theorems/31b5e593-b143-5032-878e-68dccddf92e9
-- title:
--   Lattice Gluing Radicals: d step1
-- statement:
--   The Lattice Gluing Radicals construction uses the d step1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LatticeGluingRadicals.lean#L4261-L4289
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LatticeGluingRadicals.lean#L4261-L4289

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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {T T' : E}
variable {F : LFlag S r T} {F' : LFlag S r T'} {Λ : Submodule (𝓞 E) S.V} {g : ℕ}
variable {F'' : LFlag S r T'} {β : S.V ≃ₗ[E] S.V}

theorem Formalism.MainNotions.LatticeGluingRadicals.d_step1 (H' : d_TermHyp Λ g F F') (H'' : d_TermHyp Λ g F F'')
    (hp : IsPair Λ F F' F'' β g) (hA3' : Hp Λ F F' = Th Λ F F' F'' β)
    (hA3'' : Hp Λ F F'' = Th'' Λ F F' F'' β) {a b c d : E}
    (G1 : ∀ y1 ∈ Ylift Λ F F', ∀ y2 ∈ Ylift Λ F F'', ∀ y1' ∈ Ylift' Λ F F',
      ∀ y2'' ∈ Ylift' Λ F F'', y1 - y2 ∈ Xsp F → y2'' - β y1' ∈ Xsp F'' →
      ∀ al al' : E, SgRel F F' y1 y1' al al' →
        SgRel F F'' y2 y2'' (a * al + b * al') (c * al + d * al')) :
    ∀ p ∈ (Formalism.HermitianLatticeCounting.LocalIntegralStructure.ZZ g : Set (E × E)),
      (a * p.1 + b * p.2, c * p.1 + d * p.2) ∈ (Formalism.HermitianLatticeCounting.LocalIntegralStructure.ZZ g : Set (E × E)) := by sorry
