-- Prove2me | solution 1 for PositivityTheory.RgHe.SM.gap_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T22:53:42.137537+00:00
-- url     : https://prove2.me/submissions/c621488f-7642-48f6-9c45-12572de9a916

import Definitions.hex_69.hex_5c.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_WordSpans_ExistsDs
import Definitions.hex_a1.hex_1f.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_WordSpans_NonVanishing
import Definitions.hex_a3.hex_bf.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_WordSpans_WordSpaces
import Definitions.hex_89.hex_50.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_WordSpans_ContinuousUmInv
import Definitions.hex_2c.hex_bc.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_WordSpans_EmbRow
import Definitions.hex_34.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_WordSpans_ModelWalkOfInputs
import Theorems.hex_6e.hex_b8.Thm_CompanionTheory_LimBd_URep_UnitaryRep_IsEquivalent_trans
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open PositivityTheory PositivityTheory.RgHe PositivityTheory.RgHe.SM
open Formalism.REAL Formalism.MainNotions.S PositivityTheory.UnitaryDecomposition Formalism.FourierDecayAlt.P.CapelliAbstractCharacter CompanionTheory.D.DSIC
namespace PositivityTheory.RgHe.SM
theorem _root_.solution {m : ℕ} {ε : Fin m → Bool} {lam : Fin m → ℝ} {h h' : ℝ} (hg : Formalism.QuantumDeterminants.GapAtLeast ε lam h) (hh : h' ≤ h) :
    Formalism.QuantumDeterminants.GapAtLeast ε lam h' := fun a b hab => hh.trans (hg a b hab)
end PositivityTheory.RgHe.SM
