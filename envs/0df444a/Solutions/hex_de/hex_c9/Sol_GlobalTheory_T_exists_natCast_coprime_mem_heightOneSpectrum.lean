-- Prove2me | solution 1 for GlobalTheory.T.exists_natCast_coprime_mem_heightOneSpectrum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-17T23:26:53.365578+00:00
-- url     : https://prove2.me/submissions/527c1814-8630-4130-9c2b-20f516cfa472

import Mathlib
import Definitions.hex_2e.hex_77.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsNatCastCoprimeMemHeightOneSpectrum
import Mathlib
import Definitions.hex_80.hex_1c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsUnifAt
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_e0.hex_68.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsNormOneIdeleOrderOneTrivialElsewhere
import Definitions.hex_d3.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsNatCastCoprimeMemHeightOneSpectrumStatement
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_eb.hex_a8.Thm_GlobalTheory_natCast_mem_heightOneSpectrum_coprime


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.L2.DIV Formalism.UG GlobalTheory.TwV GlobalTheory.TwV.Xc TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] (p : ℕ), p.Prime → ∀ (P : HeightOneSpectrum (𝓞 E)), ((p : ℕ) : 𝓞 E) ∉ P.asIdeal → ∃ ℓ : ℕ, 0 < ℓ ∧ ((ℓ : ℕ) : 𝓞 E) ∈ P.asIdeal ∧ Nat.Coprime ℓ p := by
  first | exact @GlobalTheory.natCast_mem_heightOneSpectrum_coprime | exact GlobalTheory.natCast_mem_heightOneSpectrum_coprime | (intros; apply GlobalTheory.natCast_mem_heightOneSpectrum_coprime <;> assumption)
end _root_.GlobalTheory.T
