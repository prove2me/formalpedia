-- Prove2me | Theorems.hex_3a.hex_82.Thm_P2M_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_diamond_conj_mem_level__ef958b420304
-- name    : P2M_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_diamond_conj_mem_level__ef958b420304
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T18:49:50.279023+00:00
-- url     : https://prove2.me/theorems/3a825a0d-b246-58fb-bf29-2b224291be18
-- title:
--   P2 M Formalism L2 Global Theory Theory Local Lattice Bases S0 diamond conj mem level  ef958b420304: P2 M Formalism L2 Global Theory Theory Local Lattice Bases S0 diamond conj mem level  ef958b420304
-- statement:
--   The P2 M Formalism L2 Global Theory Theory Local Lattice Bases S0 diamond conj mem level  ef958b420304 construction uses the P2 M Formalism L2 Global Theory Theory Local Lattice Bases S0 diamond conj mem level  ef958b420304 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/DiagonalSlopes/EqOneOfCoprimeTorsionTwoPrimes.lean#L215-L250
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/DiagonalSlopes/EqOneOfCoprimeTorsionTwoPrimes.lean#L215-L250

import Definitions.hex_d2.hex_21.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_Statement
import Definitions.hex_f5.hex_f9.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_CharacterFiniteLevelZeroOfForms
import Definitions.hex_64.hex_6c.Def_Formalism_LocalToGlobal_GroupLattices_TrivialTransfer_OneAddPowOfSq
import Definitions.hex_52.hex_28.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_EqOneOfCoprimeTorsionTwoPrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
  {gp : Fin 2 → ℕ}

theorem P2M_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_diamond_conj_mem_level__ef958b420304 (S : StepLevel F E σ J T f bad) (v : HeightOneSpectrum (𝓞 F))
    (hv : (T : 𝓞 F) ∈ v.asIdeal) {k : ℤ} {δ : UPts σ J (FiniteAdeleRing (𝓞 F) F)}
    (h : IsDia S v hv k δ) (κ : S.U) : δ.1⁻¹ * κ.1 * δ.1 ∈ S.U := by sorry

alias «Formalism».«L2».«GlobalTheoryTheory».«LocalLatticeBases».«S0».«diamond_conj_mem_level'» := P2M_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_diamond_conj_mem_level__ef958b420304
