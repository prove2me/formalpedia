-- Prove2me | Theorems.hex_00.hex_34.Thm_GlobalTheory_Mem_Col2_PtExist_exists_modify
-- name    : GlobalTheory.Mem.Col2.PtExist.exists_modify
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:32:50.7245+00:00
-- url     : https://prove2.me/theorems/0034df29-b79d-5382-8c8d-eb1a220b8b98
-- title:
--   Pt Exist: exists modify
-- statement:
--   The Pt Exist construction uses the exists modify property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ValuedLtOfMem.lean#L219-L295
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ValuedLtOfMem.lean#L219-L295

import Mathlib
import Definitions.hex_bb.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ReferenceCharactersFactorTame
import Definitions.hex_6b.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFiniteAdelicPointLatticeEqSelfDual
import Definitions.hex_3d.hex_0d.Def_Formalism_LocalToGlobal_Columns_AdelicLemmas
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 ReciprocityTheory.Neutral.Bridge.HCFR Neutral.B1
open Formalism.L2.Host (HChar atFin)
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.PtExist
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
local notation "ι" => Formalism.UG.inclE (F := F) (FiniteAdeleRing (𝓞 F) F)
variable [StarRing E] (hc : CMData F E)
local notation "σ" => Formalism.UG.sigR (CMData.sig hc) (FiniteAdeleRing (𝓞 F) F)
variable (Q : Finset (HeightOneSpectrum (𝓞 E)))
variable {hc Q} {n : ℕ}

theorem GlobalTheory.Mem.Col2.PtExist.exists_modify (hQ : ∀ P ∈ Q, conjPrime₂ P ∉ Q) {x : GL (Fin n) (AfE F E)} (hx : x ∈ UAd hc n)
    (fr : HeightOneSpectrum (𝓞 E) → Sp E n ≃ₗ[E] Sp E n)
    (hfr : ∀ P ∈ Q, CharValCompare.IsFr P (Formalism.UG.CS.globLat x (stdLat E n)) (fr P)) :
    ∃ g ∈ UAd hc n, Formalism.L2.Herm.Carries g (stdLat E n) (Formalism.UG.CS.globLat x (stdLat E n)) ∧
      (∀ P ∈ Q, ∀ i j, adAt F P ((g : Matrix (Fin n) (Fin n) (AfE F E)) i j) = algebraMap E _ (mat (fr P) i j)) ∧
      ∀ w ∉ Q, conjPrime₂ w ∉ Q → ∀ v i, adAt F w (pullV g v i) = adAt F w (Formalism.L2.Col.pullV x v i) := by sorry
