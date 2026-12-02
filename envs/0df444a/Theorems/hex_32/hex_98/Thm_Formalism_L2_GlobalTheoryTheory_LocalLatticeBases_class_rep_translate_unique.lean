-- Prove2me | Theorems.hex_32.hex_98.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_class_rep_translate_unique
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.class_rep_translate_unique
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T12:43:32.66815+00:00
-- url     : https://prove2.me/theorems/3298d309-a868-5602-9404-0d36488d87de
-- title:
--   Local Lattice Bases: class rep translate unique
-- statement:
--   The Local Lattice Bases construction uses the class rep translate unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/ValuationClassTranslateMem.lean#L28-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/ValuationClassTranslateMem.lean#L28-L70

import Definitions.hex_95.hex_61.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_FrobeniusNoKernelOfFrobeniusSimilitude
import Definitions.hex_eb.hex_ed.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_ValuationClassTranslateMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
open Formalism.GradedWeylDivisibility (blockAct)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
  {ι : Type} [Fintype ι]

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.class_rep_translate_unique (S : StepLevel F E σ J T f bad) {C : Type} (yc : C → UPts σ J (FiniteAdeleRing (𝓞 F) F))
    (hinj : Function.Injective (fun c => (Quotient.mk'' (yc c) : Cls S)))
    (hstab : ∀ c (γ : GL (Fin n) E), γ ∈ UJ (σ : E →+* E) J →
      bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) γ ∈ S.U.map (MulAut.conj (yc c).1).toMonoidHom → γ = 1)
    (c1 c2 : C) (γ1 γ2 : GL (Fin n) E) (h1 : γ1 ∈ UJ (σ : E →+* E) J) (h2 : γ2 ∈ UJ (σ : E →+* E) J)
    (κ1 κ2 : S.U)
    (e : bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) γ1 * (yc c1).1 * κ1.1 =
      bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) γ2 * (yc c2).1 * κ2.1) :
    c1 = c2 ∧ γ1 = γ2 ∧ κ1 = κ2 := by sorry
