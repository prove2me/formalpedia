-- Prove2me | Theorems.hex_2e.hex_8c.Thm_P2M_GlobalTheory_BaseFrameLat_locP_map_equiv__3d6a5539fda0
-- name    : P2M_GlobalTheory_BaseFrameLat_locP_map_equiv__3d6a5539fda0
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:06:59.046063+00:00
-- url     : https://prove2.me/theorems/2e8cec6e-a886-546a-a976-deafab7b5060
-- title:
--   P2 M Global Theory Base Frame Lat loc P map equiv  3d6a5539fda0: P2 M Global Theory Base Frame Lat loc P map equiv  3d6a5539fda0
-- statement:
--   The P2 M Global Theory Base Frame Lat loc P map equiv  3d6a5539fda0 construction uses the P2 M Global Theory Base Frame Lat loc P map equiv  3d6a5539fda0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ChartBaseFrameBadPrimeEqCompanionLattice.lean#L15-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ChartBaseFrameBadPrimeEqCompanionLattice.lean#L15-L29

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_6d.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_IntegralGLSuccEmbeddingMemParahoricTimesPrincipa
import Definitions.hex_74.hex_96.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TransportedFrameStandardLocalEqLocalizationStatement
import Definitions.hex_19.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicPointLatticeMulRationalGLStatement
import Definitions.hex_78.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalisationEqStdAtOfCongruentOneAtPrimeStatement
import Definitions.hex_cf.hex_24.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CompanionLatticeAdelicLatticeLocalizationEqStatement
import Definitions.hex_b5.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CompanionHermitianLatticeFgStatement
import Definitions.hex_0f.hex_28.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChartBaseFrameBadPrimeEqCompanionLattice
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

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

theorem P2M_GlobalTheory_BaseFrameLat_locP_map_equiv__3d6a5539fda0 {R W W' : Type*} [CommRing R] [AddCommGroup W] [Module R W] [AddCommGroup W'] [Module R W']
    (e : W ≃ₗ[R] W') (q : Ideal R) [q.IsPrime] (Λ : Submodule R W) :
    Formalism.HermitianLatticesTheory.localization₂ q (Λ.map (e : W →ₗ[R] W')) = (Formalism.HermitianLatticesTheory.localization₂ q Λ).map (e : W →ₗ[R] W') := by sorry

alias «GlobalTheory».«BaseFrameLat».«locP_map_equiv'» := P2M_GlobalTheory_BaseFrameLat_locP_map_equiv__3d6a5539fda0
