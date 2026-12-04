-- Prove2me | Theorems.hex_21.hex_69.Thm_P2M_GlobalTheory_OneMapRefCompare_adC__smul_3f1a45de60eb
-- name    : P2M_GlobalTheory_OneMapRefCompare_adC__smul_3f1a45de60eb
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:51:30.781778+00:00
-- url     : https://prove2.me/theorems/21695196-06fc-5499-913e-b102a0edb3a2
-- title:
--   P2 M Global Theory One Map Ref Compare ad C  smul 3f1a45de60eb: P2 M Global Theory One Map Ref Compare ad C  smul 3f1a45de60eb
-- statement:
--   The P2 M Global Theory One Map Ref Compare ad C  smul 3f1a45de60eb construction uses the P2 M Global Theory One Map Ref Compare ad C  smul 3f1a45de60eb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/OneMapTypingsEquiv.lean#L134-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/OneMapTypingsEquiv.lean#L134-L140

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_81.hex_f2.Def_Development_AbelianVarietyTheory_BlockTheory_RationalLaws_RationalAdjointLaw
import Definitions.hex_d4.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConstOfConstOnDictLat
import Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquivAtRecordOfEquivRow
import Definitions.hex_87.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteGroupActsByLiftTranslationPrincipalType
import Definitions.hex_05.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstRelIffTwistFactorAt
import Definitions.hex_e9.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoeffRoots
import Definitions.hex_8e.hex_89.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LevelActionMemCuspForms
import Definitions.hex_ca.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCovPinNotIsXiDet
import Definitions.hex_15.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCoversOfHalves
import Definitions.hex_ea.hex_38.Def_Development_AbelianVarietyTheory_Counterexamples_DegenerateExamples_ExistsCovPinIff
import Definitions.hex_01.hex_f3.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_OfBeforeProjector
import Definitions.hex_3f.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneMapTypingsEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open GlobalTheory GlobalTheory.OneMapRefCompare
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism Formalism.IndefR Formalism.IndefR.FWT Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links
  Formalism.IndefR.Mult Formalism.L2.Pj
open GlobalTheory.IndefiniteRowSideFullHecke.LatticeDeterminantCharacters
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (T : CoreJ D) (i : Fin D.R.m) {c' : Coeff T.Q.l} (hle : T.Q.c.F ≤ c'.F)
  (hV : T.V ((i : ℕ) + 1) (sigB T hle) = Wc D i)

theorem P2M_GlobalTheory_OneMapRefCompare_adC__smul_3f1a45de60eb (a : (D.host.E →+* ℂ) × ℕ → ℕ) (cc : Cmp T i hle → ℂ) (u : c'.F)
    (f : Rul (T.Q.Xo ((i : ℕ) + 1)) c') (g : GA D (Wc D i)) :
    adC' T i hle hV a cc (u • f) g = (u : ℂ) * adC' T i hle hV a cc f g := by sorry

alias «GlobalTheory».«OneMapRefCompare».«adC'_smul» := P2M_GlobalTheory_OneMapRefCompare_adC__smul_3f1a45de60eb
