-- Prove2me | solution 1 for GlobalTheory.PtCore.SameTwist.twOf_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:28:14.729725+00:00
-- url     : https://prove2.me/submissions/48040fae-c15f-40fa-8dea-1ff77eef7e0e

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_21.hex_f1.Def_Formalism_LocalRingCardinality_DataNChTie
import Definitions.hex_49.hex_02.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_LatticeConditions
import Definitions.hex_0a.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BlockComplementLattice
import Definitions.hex_76.hex_37.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_TwistedTriples
import Definitions.hex_15.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsJumpMultiset
import Definitions.hex_bd.hex_81.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_T2SpaceCoefficientRing
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsRhoPtOfSplitting

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory GlobalTheory.PtCore
variable (D : D7)
namespace GlobalTheory.PtCore
namespace SameTwist
theorem _root_.solution {D : D7} {C : NChoice D} (h : SameTwist D C) (a : D.nd.Loc) :
    D.ntw.twOf a = C.twI (D.nd.w a) := (h a).1
end SameTwist
end GlobalTheory.PtCore
