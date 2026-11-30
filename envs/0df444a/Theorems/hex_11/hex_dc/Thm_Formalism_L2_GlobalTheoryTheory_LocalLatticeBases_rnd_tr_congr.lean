-- Prove2me | Theorems.hex_11.hex_dc.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_rnd_tr_congr
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.rnd_tr_congr
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T09:09:50.765171+00:00
-- url     : https://prove2.me/theorems/11dc27dd-0e5b-5020-a4ef-f71dd18fc38a
-- title:
--   Local Lattice Bases: rnd tr congr
-- statement:
--   The Local Lattice Bases construction uses the rnd tr congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/FrameTranslate.lean#L28-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/FrameTranslate.lean#L28-L31

import Definitions.hex_95.hex_61.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_FrobeniusNoKernelOfFrobeniusSimilitude
import Definitions.hex_ca.hex_23.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_FrameTranslate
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
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
  {ι : Type} [Fintype ι]

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.rnd_tr_congr (emb : ι → E →+* ℂ) (hc : ∀ τ x, emb τ (σ x) = starRingEnd ℂ (emb τ x))
    {a b : GL (Fin n) E} (hab : a = b) (ha : a ∈ UJ (σ : E →+* E) J) (hb : b ∈ UJ (σ : E →+* E) J)
    (y : Frames (gramC J emb)) : frameTranslate emb hc a ha y = frameTranslate emb hc b hb y := by sorry
