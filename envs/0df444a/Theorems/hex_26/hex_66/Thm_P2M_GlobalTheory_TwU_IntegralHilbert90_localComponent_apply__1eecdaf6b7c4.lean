-- Prove2me | Theorems.hex_26.hex_66.Thm_P2M_GlobalTheory_TwU_IntegralHilbert90_localComponent_apply__1eecdaf6b7c4
-- name    : P2M_GlobalTheory_TwU_IntegralHilbert90_localComponent_apply__1eecdaf6b7c4
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T21:47:43.930254+00:00
-- url     : https://prove2.me/theorems/2666ead4-23b5-5caa-9756-678f9e7d366a
-- title:
--   P2 M Global Theory Tw U Integral Hilbert90 local Component apply  1eecdaf6b7c4: P2 M Global Theory Tw U Integral Hilbert90 local Component apply  1eecdaf6b7c4
-- statement:
--   The P2 M Global Theory Tw U Integral Hilbert90 local Component apply  1eecdaf6b7c4 construction uses the P2 M Global Theory Tw U Integral Hilbert90 local Component apply  1eecdaf6b7c4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsIntegralHilbert90DetHostField.lean#L21-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsIntegralHilbert90DetHostField.lean#L21-L21

import Mathlib
import Definitions.hex_c2.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdLawAtOfSteps
import Definitions.hex_78.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsUnitaryOneFiniteAdelicOfDetNormOne
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_68.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_H90RangeEqNormOneOfIsQuad
import Definitions.hex_43.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIntegralHilbert90DetHostField
import Theorems.hex_d3.hex_06.Thm_P2M_Formalism_L2_G_Cmp_localComponent_apply__d2a02488885a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.UG Formalism.L2.Col Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat Formalism.L2.Forms Formalism.L2.Ker Formalism.MainNotions Formalism.L2.DIV Formalism.MainNotions.G GlobalTheory.TwU
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.TwU GlobalTheory.TwU.IntegralHilbert90
open GlobalTheory.AdeleBaseChange
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem P2M_GlobalTheory_TwU_IntegralHilbert90_localComponent_apply__1eecdaf6b7c4 (P : HeightOneSpectrum (𝓞 E)) (z : FiniteAdeleRing (𝓞 E) E) : evP P z = z P := by sorry

alias «GlobalTheory».«TwU».«IntegralHilbert90».«localComponent_apply₂» := P2M_GlobalTheory_TwU_IntegralHilbert90_localComponent_apply__1eecdaf6b7c4
