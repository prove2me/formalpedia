-- Prove2me | Theorems.hex_2f.hex_86.Thm_GlobalTheory_Mem_Col2_ValTie_mem_valC_comp
-- name    : GlobalTheory.Mem.Col2.ValTie.mem_valC_comp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:46:41.721808+00:00
-- url     : https://prove2.me/theorems/2f862406-7e5b-5a7f-9b01-3583d33814cd
-- title:
--   Val Tie: mem val C comp
-- statement:
--   The Val Tie construction uses the mem val C comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HermitianChartComplexRationalIntegralForms.lean#L349-L354
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HermitianChartComplexRationalIntegralForms.lean#L349-L354

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_2e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevOkTwists
import Definitions.hex_8c.hex_93.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExtUHInjective
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_64.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBasisAtOfIsLocBasis
import Definitions.hex_1a.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPointOfRationalUnitaryAdelicMul
import Definitions.hex_d4.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianChartComplexRationalIntegralForms
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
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
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.ValTie
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.L2.Forms Formalism.BasicNotions
open scoped TensorProduct
open Formalism.L2.Col Formalism.L2.DIV
variable {E K ι : Type} [Field E] [NumberField E] [StarRing E] [Field K] [NumberField K] [StarRing K] [Fintype ι] {n : ℕ}
  (S : GStep E K n) (emb : ι → E →+* K) (σ : K →+* ℂ) (lam : ι → DomWeight n)
variable {F : Type} [Field F] [NumberField F] [Algebra F E] {sg : E →ₐ[F] E} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ}
  {bad : Set (HeightOneSpectrum (𝓞 F))}

theorem GlobalTheory.Mem.Col2.ValTie.mem_valC_comp {G G' : ι → Matrix (Fin n) (Fin n) ℂ} {l l' : ι → DomWeight n} (hl : l' = l) (v : Frames G → ℂ)
    (p : Frames G' → Frames G) (hp : ∀ z, (p z).1 = z.1) : (fun z => v (p z)) ∈ ValC G' l' ↔ v ∈ ValC G l := by sorry
