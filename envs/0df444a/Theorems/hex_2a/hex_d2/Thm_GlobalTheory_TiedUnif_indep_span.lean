-- Prove2me | Theorems.hex_2a.hex_d2.Thm_GlobalTheory_TiedUnif_indep_span
-- name    : GlobalTheory.TiedUnif.indep_span
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:34:32.237182+00:00
-- url     : https://prove2.me/theorems/2ad26eaa-8249-5d20-9904-0ba600a81b7e
-- title:
--   Tied Unif: indep span
-- statement:
--   The Tied Unif construction uses the indep span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LUnifOfRhoGeoEquivAll.lean#L123-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LUnifOfRhoGeoEquivAll.lean#L123-L145

import Mathlib
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_b5.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_RhoGeo
import Definitions.hex_be.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LUnifOfRhoGeoEquivAll
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module MeasureTheory
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Arith Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.L2.Pj
  Formalism.IndefR.FWT
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.TiedUnif
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] {C : Type} [AddCommGroup C] [Module K C]
  {WL : Type} [AddCommGroup WL] [Module L WL] [Module K WL] [IsScalarTower K L WL]
  {W : (L →+* ℂ) → Type} [∀ σ, NormedAddCommGroup (W σ)] [∀ σ, InnerProductSpace ℂ (W σ)] {G : Type} [Group G]

theorem GlobalTheory.TiedUnif.indep_span (F : FormsL L K WL W G) (h : F.IsKsForm) (e : C ≃ₗ[K] F.WK) (σ : L →+* ℂ) {y : C → W σ} {s : ℂ} (hs : s ≠ 0)
    (hy : ∀ f, F.j σ (e f : WL) = s • y f)
    (h1 : ∀ (m : ℕ) (b : Fin m → C), LinearIndependent K b → LinearIndependent ℂ fun k => y (b k))
    (h2 : Submodule.span ℂ (Set.range y) = ⊤) :
    (∀ (m : ℕ) (x : Fin m → WL), LinearIndependent L x → LinearIndependent ℂ fun k => F.j σ (x k)) ∧
      Submodule.span ℂ (Set.range (F.j σ)) = ⊤ := by sorry
