-- Prove2me | Theorems.hex_0a.hex_92.Thm_P2M_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_diamond_conj_mem_level__8da72d5cf2f6
-- name    : P2M_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_diamond_conj_mem_level__8da72d5cf2f6
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:17:49.743882+00:00
-- url     : https://prove2.me/theorems/0a929cf0-372f-5b77-858d-ce8925392b02
-- title:
--   P2 M Formalism L2 Global Theory Theory Local Lattice Bases diamond conj mem level  8da72d5cf2f6: P2 M Formalism L2 Global Theory Theory Local Lattice Bases diamond conj mem level  8da72d5cf2f6
-- statement:
--   The P2 M Formalism L2 Global Theory Theory Local Lattice Bases diamond conj mem level  8da72d5cf2f6 construction uses the P2 M Formalism L2 Global Theory Theory Local Lattice Bases diamond conj mem level  8da72d5cf2f6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/EqOneOfCoprimeTorsionTwoPrimes.lean#L256-L269
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/EqOneOfCoprimeTorsionTwoPrimes.lean#L256-L269

import Definitions.hex_d2.hex_21.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_Statement
import Definitions.hex_64.hex_6c.Def_Formalism_LocalToGlobal_GroupLattices_TrivialTransfer_OneAddPowOfSq
import Definitions.hex_dd.hex_c5.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_EqOneOfCoprimeTorsionTwoPrimes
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
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
  {gp : Fin 2 → ℕ}

theorem P2M_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_diamond_conj_mem_level__8da72d5cf2f6 (S : StepLevel F E σ J T f bad) (v : HeightOneSpectrum (𝓞 F))
    (hv : (T : 𝓞 F) ∈ v.asIdeal) {k : ℤ} {δ : UPts σ J (FiniteAdeleRing (𝓞 F) F)}
    (h : IsDia S v hv k δ) (κ : S.U) : δ.1⁻¹ * κ.1 * δ.1 ∈ S.U := by sorry

alias «Formalism».«L2».«GlobalTheoryTheory».«LocalLatticeBases».«diamond_conj_mem_level'» := P2M_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_diamond_conj_mem_level__8da72d5cf2f6
