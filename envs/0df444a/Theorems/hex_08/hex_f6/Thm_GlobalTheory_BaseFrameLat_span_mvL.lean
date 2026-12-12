-- Prove2me | Theorems.hex_08.hex_f6.Thm_GlobalTheory_BaseFrameLat_span_mvL
-- name    : GlobalTheory.BaseFrameLat.span_mvL
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T10:55:47.045418+00:00
-- url     : https://prove2.me/theorems/08f6105b-f38c-5079-bbdb-3aefd5f28f72
-- title:
--   Base Frame Lat: span mv L
-- statement:
--   The Base Frame Lat construction uses the span mv L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ChartBaseFrameBadPrimeEqCompanionLattice.lean#L42-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ChartBaseFrameBadPrimeEqCompanionLattice.lean#L42-L49

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_6d.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_IntegralGLSuccEmbeddingMemParahoricTimesPrincipa
import Definitions.hex_74.hex_96.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TransportedFrameStandardLocalEqLocalizationStatement
import Definitions.hex_19.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicPointLatticeMulRationalGLStatement
import Definitions.hex_78.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalisationEqStdAtOfCongruentOneAtPrimeStatement
import Definitions.hex_cf.hex_24.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CompanionLatticeAdelicLatticeLocalizationEqStatement
import Definitions.hex_b5.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CompanionHermitianLatticeFgStatement
import Definitions.hex_0f.hex_28.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChartBaseFrameBadPrimeEqCompanionLattice
import Theorems.hex_79.hex_7c.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_B5_AdmissibleUnits_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.UG Formalism.L2.Col Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat Formalism.L2.Forms Formalism.L2.Ker Formalism.MainNotions Formalism.L2.DIV Formalism.MainNotions.G GlobalTheory.TwU GlobalTheory.TwV
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.BaseFrameLat

theorem GlobalTheory.BaseFrameLat.span_mvL {E : Type} [Field E] [NumberField E] [StarRing E] {N : ℕ} (c : GL (Fin N) E) (Λ : Submodule (𝓞 E) (Fin N → E))
    (h : Submodule.span E (Λ : Set (Fin N → E)) = ⊤) : Submodule.span E ((mvL c Λ : Submodule (𝓞 E) (Fin N → E)) : Set (Fin N → E)) = ⊤ := by sorry
