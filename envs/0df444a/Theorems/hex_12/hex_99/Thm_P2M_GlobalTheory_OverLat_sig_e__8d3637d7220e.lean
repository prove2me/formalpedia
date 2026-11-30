-- Prove2me | Theorems.hex_12.hex_99.Thm_P2M_GlobalTheory_OverLat_sig_e__8d3637d7220e
-- name    : P2M_GlobalTheory_OverLat_sig_e__8d3637d7220e
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:26:07.494513+00:00
-- url     : https://prove2.me/theorems/1299df03-a463-4fa9-8e6c-a904336f595b
-- title:
--   P2 M Global Theory Over Lat sig e  8d3637d7220e: P2 M Global Theory Over Lat sig e  8d3637d7220e
-- statement:
--   The P2 M Global Theory Over Lat sig e  8d3637d7220e construction uses the P2 M Global Theory Over Lat sig e  8d3637d7220e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MemLocLatOverLat.lean#L211-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MemLocLatOverLat.lean#L211-L213

import Mathlib
import Definitions.hex_42.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_OverLatticeIffSelfDualOverBase
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_66.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdelicLatticeCompletionLocalGlobalStatement
import Definitions.hex_97.hex_86.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsLatticeVectorApproxAllFinitePlacesStatement
import Definitions.hex_2c.hex_22.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemDualSetOfMemSpan
import Definitions.hex_06.hex_41.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DualOfDualFrames
import Definitions.hex_77.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ImportsExtra
import Definitions.hex_e6.hex_62.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsSplittingOfCharacter
import Definitions.hex_8b.hex_77.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsAddEquivField
import Definitions.hex_96.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsSecondFunctional
import Definitions.hex_ae.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MulVecMemIff
import Definitions.hex_71.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemRangeBcOfTransposeMulEqOne
import Definitions.hex_96.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemLocLatOverLat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.OverLat
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions GlobalTheory.IndefiniteRowSideFullHecke.SplittingProjection GlobalTheory.OverCompare
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {k : ℕ}
  {σ : E →ₐ[F] E} {v : HeightOneSpectrum (𝓞 F)}
  {s : E ⊗[F] v.adicCompletion F ≃+* v.adicCompletion F × v.adicCompletion F}

theorem P2M_GlobalTheory_OverLat_sig_e__8d3637d7220e (hs : IsSplitting σ v s) : sigR σ (v.adicCompletion F) (e₂ hs) = e₁ hs := by sorry

alias «GlobalTheory».«OverLat».«sig_e₂» := P2M_GlobalTheory_OverLat_sig_e__8d3637d7220e
