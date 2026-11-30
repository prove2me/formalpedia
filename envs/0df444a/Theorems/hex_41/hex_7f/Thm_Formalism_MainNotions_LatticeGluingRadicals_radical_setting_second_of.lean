-- Prove2me | Theorems.hex_41.hex_7f.Thm_Formalism_MainNotions_LatticeGluingRadicals_radical_setting_second_of
-- name    : Formalism.MainNotions.LatticeGluingRadicals.radical_setting_second_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:21:23.443485+00:00
-- url     : https://prove2.me/theorems/417f9ced-2371-47c8-b2f9-47789b67b464
-- title:
--   Lattice Gluing Radicals: radical setting second of
-- statement:
--   The Lattice Gluing Radicals construction uses the radical setting second of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LatticeGluingRadicals.lean#L2869-L2886
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LatticeGluingRadicals.lean#L2869-L2886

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
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.MainNotions.LatticeGluingRadicals.radical_setting_second_of (D : D7) (Λ : VanishingOnXAndXPlusGluing.LatS D) (g : ℕ) {T T' : ℕ} (F : VanishingOnXAndXPlusGluing.FlS D T)
    (F' F'' : VanishingOnXAndXPlusGluing.FlS D T') (β : (hS D).V ≃ₗ[D.host.E] (hS D).V)
    (W : Submodule D.host.E (hS D).V)
    (hSt : StarConj D.host.E) (hΛ : Submodule.IsLattice D.host.E Λ)
    (hUni : Formalism.HermitianLatticesTheory.IsUnimodular (hS D).hT Λ) (hP : IsPair Λ F F' F'' β g)
    (hU' : HU Λ F F') (hN' : HNd F F') (hU'' : HU Λ F F'') (hN'' : HNd F F'')
    (hPos : PosX F) (hPos'' : PosX F'') (hW : WHyp D F W)
    (h1 : finrank D.host.E (Hp Λ F F') = D.R.k - 1)
    (h2 : finrank D.host.E (Hp Λ F F'') = D.R.k - 1)
    (h4 : latDet (hS D) (Mlat Λ F F' F'' β g) ^ 2 =
      latDet (hS D) (La Λ g F F') * latDet (hS D) (La Λ g F F'') /
        (latDet (hS D) (Psi Λ F F' F'' β W (La Λ g F F')) *
          latDet (hS D) (Psi Λ F F' F'' β W (La Λ g F F'')))) :
    VanishingOnXAndXPlusGluing.LatticeSpanEquality D Λ g F F' F'' β W := by sorry
