-- Prove2me | Theorems.hex_31.hex_32.Thm_Formalism_MainNotions_LatticeGluingRadicals_h_latDet_Psi
-- name    : Formalism.MainNotions.LatticeGluingRadicals.h_latDet_Psi
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T09:12:40.522086+00:00
-- url     : https://prove2.me/theorems/3132c319-cd9e-4561-bdf8-6b0dd29ef1ae
-- title:
--   Lattice Gluing Radicals: h lat Det Psi
-- statement:
--   The Lattice Gluing Radicals construction uses the h lat Det Psi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LatticeGluingRadicals.lean#L6476-L6494
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LatticeGluingRadicals.lean#L6476-L6494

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
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {Λ : Submodule (𝓞 E) S.V} {T T' : E} {g : ℕ}
variable {F : LFlag S r T} {F' F'' : LFlag S r T'} {β : S.V ≃ₗ[E] S.V}

theorem Formalism.MainNotions.LatticeGluingRadicals.h_latDet_Psi {W : Submodule E S.V} {k : ℕ} (hW : WHypG F W k) {Hs Θs : Submodule E S.V}
    (hH : Hs ≤ orth S (Xplus F)) (hHX0 : Hs ⊓ Xsp F = ⊥) (hΘ : Θs ≤ Hs)
    (hΘX : Θs ⊔ Xsp F = Th Λ F F' F'' β ⊔ Xsp F) {L : Submodule (𝓞 E) S.V} (hL : L ≤ toO S Hs) :
    latDet S (Psi Λ F F' F'' β W L) = latDet S (h_Pr L Hs Θs) := by sorry
