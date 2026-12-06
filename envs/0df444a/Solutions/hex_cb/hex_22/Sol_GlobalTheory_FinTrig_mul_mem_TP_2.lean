-- Prove2me | solution 2 for GlobalTheory.FinTrig.mul_mem_TP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T19:46:57.948586+00:00
-- url     : https://prove2.me/submissions/9e53b7c2-e09d-48bb-9e24-4495f2786960

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
import Definitions.hex_7a.hex_53.Def_GroundTheory_GlobalFields_TateThesis_AdelicChar
import Definitions.hex_93.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIntLevelSchwartzBruhatFiniteAdelicStatement
import Definitions.hex_5b.hex_71.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StandardCharSeparatesIntegralFiniteAdelesStatement
import Definitions.hex_d3.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsTrigPolynomialAnnihilatingAdelicSchwartz
import Theorems.hex_46.hex_c6.Thm_GlobalTheory_FinTrig_chi_mul
import Theorems.hex_bd.hex_66.Thm_GlobalTheory_FinTrig_add_mem_adelicVectorsZeroArchimedean
import Theorems.hex_ef.hex_12.Thm_Formalism_L2_NCov_chi_mul
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_c2.hex_21.Thm_GlobalTheory_RootEx_Model_chi_mul
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.FinTrig
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
local notation "Ô" => GroundTheory.Global.integralFiniteAdeles (𝓞 F) F
namespace GlobalTheory.FinTrig
theorem _root_.solution (ψ : AddChar (AF F) ℂ) {f g : (κ → AF F) → ℂ} (hf : f ∈ TP ψ) (hg : g ∈ TP ψ) :
    f * g ∈ TP ψ := by
  have hle : TP ψ * TP ψ ≤ TP (κ := κ) ψ := by
    rw [TP, Submodule.span_mul_span]
    apply Submodule.span_mono
    rintro _ ⟨a, ⟨q, hq, rfl⟩, b, ⟨q', hq', rfl⟩, rfl⟩
    exact ⟨q + q', add_mem_adelicVectorsZeroArchimedean hq hq', (chi_mul ψ q q').symm⟩
  exact hle (Submodule.mul_mem_mul hf hg)
end GlobalTheory.FinTrig
