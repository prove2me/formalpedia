-- Prove2me | Theorems.hex_0b.hex_1a.Thm_UpperTheory_V_Z_Sym_Pl_chiUnr
-- name    : UpperTheory.V.Z.Sym.Pl.chiUnr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T16:53:53.300982+00:00
-- url     : https://prove2.me/theorems/0b1adad4-0728-58b5-8784-605e16433b0d
-- title:
--   Pl: chi Unr
-- statement:
--   The Pl construction uses the chi Unr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/GeneralizedEigenspaces/PlacesOverFinite/ChiUnr.lean#L64-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/GeneralizedEigenspaces/PlacesOverFinite/ChiUnr.lean#L64-L88

import Definitions.hex_4d.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GeneralizedEigenspaces_PlacesOverFinite_LinkedEndEOf
import Definitions.hex_82.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ClsFacts
import Definitions.hex_0a.hex_46.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GeneralizedEigenspaces_PlacesOverFinite_ChiUnr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.GalOfCusp IsLocalRing UpperTheory.V.HV UpperTheory.V.U3 UpperTheory.V.Base UpperTheory.V.Af UpperTheory.V.Sd
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Pl

theorem UpperTheory.V.Z.Sym.Pl.chiUnr : ChiUnr := by sorry
