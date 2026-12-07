-- Prove2me | solution 1 for DiscreteGroups.sglob.DzType.artEx_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:13:59.633415+00:00
-- url     : https://prove2.me/submissions/fde09cc3-6e40-4d01-bc5a-a68735893cbc

import Definitions.hex_13.hex_6b.Def_Development_DiscreteGroups_GlobalIrreducibility_DzMatchCut
import Definitions.hex_7c.hex_25.Def_Development_DiscreteGroups_GlobalIrreducibility_DzLCusp
import Definitions.hex_57.hex_f3.Def_Development_DiscreteGroups_GlobalIrreducibility_DzLDepth
import Definitions.hex_c7.hex_f6.Def_Development_DiscreteGroups_GlobalIrreducibility_DzLTame
import Definitions.hex_5f.hex_79.Def_Development_DiscreteGroups_GlobalIrreducibility_EqTraceSmulOfFinrankOne
import Definitions.hex_07.hex_20.Def_Development_DiscreteGroups_GlobalIrreducibility_DzPinFinal
import Definitions.hex_e3.hex_9d.Def_Development_DiscreteGroups_GlobalIrreducibility_DzDigMain
import Definitions.hex_8f.hex_a6.Def_Development_DiscreteGroups_GlobalIrreducibility_DzKondo
import Definitions.hex_24.hex_c7.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFinPair
import Definitions.hex_4d.hex_0b.Def_Development_DiscreteGroups_GlobalIrreducibility_ExistsEqMulShiftToCircle
import Definitions.hex_b1.hex_13.Def_Development_DiscreteGroups_GlobalIrreducibility_FixedNeBotOfEquiv
import Definitions.hex_02.hex_8d.Def_Development_DiscreteGroups_GlobalIrreducibility_PhiTilde
import Definitions.hex_7e.hex_d1.Def_Development_DiscreteGroups_GlobalIrreducibility_LTw
import Definitions.hex_30.hex_5d.Def_Development_DiscreteGroups_GlobalIrreducibility_DzTameRec
import Definitions.hex_97.hex_e6.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvGen
import Definitions.hex_91.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChevalleyUnitsStatement
import Definitions.hex_b3.hex_e3.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeMain
import Definitions.hex_de.hex_80.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeIter
import Definitions.hex_50.hex_f0.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGalEps
import Definitions.hex_8d.hex_57.Def_Development_DiscreteGroups_GlobalIrreducibility_NarrowBigHolds
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType
namespace DiscreteGroups.sglob.DzType
theorem _root_.solution (hX : GlobalTheory.Published.LocalLanglandsExists) : ∀ (L Ω : Type) [Field L] [NumberField L] [Field Ω] [Algebra L Ω]
    [IsAlgClosure L Ω] (A : ValuationSubring Ω) (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers L))
    (h : Formalism.ConjugateSelfDual.IsPlaceOver A v), ∃ a, GlobalTheory.LocLanglands.IsLocalArtin h a := by
  intro L Ω _ _ _ _ _ A v h
  obtain ⟨rc, a, ha, -⟩ := hX L Ω A v h
  exact ⟨a, ha⟩
end DiscreteGroups.sglob.DzType
