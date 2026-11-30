-- Prove2me | Theorems.hex_36.hex_a7.Thm_Formalism_MainNotions_DIV_square_hypotheses_of_parts
-- name    : Formalism.MainNotions.DIV.square_hypotheses_of_parts
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:53:51.291395+00:00
-- url     : https://prove2.me/theorems/36a7f0bd-7b15-595e-989a-1ae1eddbf5aa
-- title:
--   DIV: square hypotheses of parts
-- statement:
--   The DIV construction uses the square hypotheses of parts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/AdmissibleRank/FreeFamilyOfLeavesAndAdmissible.lean#L830-L847
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/AdmissibleRank/FreeFamilyOfLeavesAndAdmissible.lean#L830-L847

import Mathlib
import Definitions.hex_26.hex_14.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_ParahoricIdxZ
import Definitions.hex_5b.hex_e3.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_DatumConjInv
import Definitions.hex_b6.hex_5a.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_DatumBlockEigen
import Definitions.hex_48.hex_3a.Def_Formalism_DoubleCosetMeasures_LowerUnipotentOrbits_LemmaU
import Definitions.hex_88.hex_a6.Def_Formalism_PeriodIntegrals_ExplicitFormulaCounts_UMultOne
import Definitions.hex_d3.hex_ec.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_FamilyAuxiliaryPrimeSize
import Definitions.hex_d3.hex_01.Def_Formalism_SharpRestriction_Divisibility_ZetaProductPairs
import Definitions.hex_15.hex_cd.Def_Formalism_SharpRestriction_Divisibility_InnerProductFormulaField
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_36.hex_d8.Def_Formalism_SharpRestriction_Divisibility_AbsolutelyIrreducibleSpan
import Definitions.hex_cc.hex_31.Def_Formalism_SharpRestriction_Divisibility_KudlaSiegelWeil
import Definitions.hex_07.hex_2e.Def_Formalism_SharpRestriction_Divisibility_CanonicalTranslateJets
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_5b.hex_a3.Def_Formalism_SharpRestriction_Divisibility_PlaceRankTwoOne
import Definitions.hex_14.hex_c9.Def_Formalism_SharpRestriction_Divisibility_GoodPartEigenspaceKernelSplitting
import Definitions.hex_82.hex_ea.Def_Formalism_DoubleCosetMeasures_StatementV
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_26.hex_53.Def_Formalism_SharpRestriction_Divisibility_FamilyThetaDenominatorValues
import Definitions.hex_7a.hex_d4.Def_Formalism_SharpRestriction_Divisibility_AdmissibleRank_FreeFamilyOfLeavesAndAdmissible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV
open Formalism.BasicNotions Formalism.BasicNotions.TH MeasureTheory
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.MainNotions.DIV.square_hypotheses_of_parts (D : D7) {V : Formalism.MainNotions.AbsolutelyIrreducibleSpan.Lev D} (L : SizeData₂ D) (XD : DivX D) {Am : AmbForm D V.S} (X : Formalism.MainNotions.AbsolutelyIrreducibleSpan.LocV D V Am)
    (K : Formalism.MainNotions.AbsolutelyIrreducibleSpan.Consts)
    (h1 : Formalism.MainNotions.SchurIrreducible.ArchimedeanRallisFirst X.ar) (h2 : Formalism.MainNotions.SchurIrreducible.ArchimedeanRallisSecond X.ar) (h3 : Formalism.MainNotions.SchurIrreducible.ArchimedeanRallisUpDownLine X.ar)
    (h4 : Formalism.MainNotions.SchurIrreducible.ArchimedeanRallisFourth X.ar) (h5 : Formalism.MainNotions.SchurIrreducible.ArchimedeanRallisFifth X.ar)
    (hD : Formalism.MainNotions.AbsolutelyIrreducibleSpan.DataAt D V L.sc.b V.kap)
    (a1 : Formalism.MainNotions.AbsolutelyIrreducibleSpan.adm1 D X) (a2r : ExtraLowerBoundAtEmbeddings D L XD X K.Cgr) (a3 : Formalism.MainNotions.AbsolutelyIrreducibleSpan.adm3 D L XD X K.Cint)
    (a4 : Formalism.MainNotions.AbsolutelyIrreducibleSpan.ArchimedeanSignatureMatching D X)
    (a8 : Formalism.MainNotions.AbsolutelyIrreducibleSpan.adm8 D X) (a9 : Formalism.MainNotions.AbsolutelyIrreducibleSpan.adm9 D L) (a10 : Formalism.MainNotions.AbsolutelyIrreducibleSpan.adm10 K.Ctr)
    (ds1 : Formalism.MainNotions.SchurIrreducible.DiscreteSeriesBlattner X.ar)
    (a14 : Formalism.MainNotions.AbsolutelyIrreducibleSpan.adm14 D X) (a15 : Formalism.MainNotions.AbsolutelyIrreducibleSpan.adm15 D L XD X K.Cgr) (a16 : Formalism.MainNotions.AbsolutelyIrreducibleSpan.adm16 D L X K.Cval)
    (a17 : Formalism.MainNotions.AbsolutelyIrreducibleSpan.adm17 D V) (a18 : Formalism.MainNotions.AbsolutelyIrreducibleSpan.adm18 D X) (a19 : Formalism.MainNotions.AbsolutelyIrreducibleSpan.adm19 D X)
    (a20 : Formalism.MainNotions.AbsolutelyIrreducibleSpan.adm20 D L X K.Cfp K.Cfp') (a21 : Formalism.MainNotions.AbsolutelyIrreducibleSpan.adm21 D L X K.Cip)
    (a22 : Formalism.MainNotions.AbsolutelyIrreducibleSpan.adm22 D L X K.Cmm) (a23 : Formalism.MainNotions.AbsolutelyIrreducibleSpan.adm23 D X) (a24 : Formalism.MainNotions.AbsolutelyIrreducibleSpan.FrobeniusExpansionCongruence D X)
    (a25 : Formalism.MainNotions.AbsolutelyIrreducibleSpan.HerrExtensionClause D X) (a26 : Formalism.MainNotions.AbsolutelyIrreducibleSpan.adm26 D X) (a27 : Formalism.MainNotions.AbsolutelyIrreducibleSpan.HerrCocycleExtensionClass D X)
    (a28 : Formalism.MainNotions.AbsolutelyIrreducibleSpan.FontaineFormalProperties D X) (a29 : Formalism.MainNotions.AbsolutelyIrreducibleSpan.AmbientMetricLowerBound D XD X) : Formalism.MainNotions.AbsolutelyIrreducibleSpan.admitted D L XD X K := by sorry
