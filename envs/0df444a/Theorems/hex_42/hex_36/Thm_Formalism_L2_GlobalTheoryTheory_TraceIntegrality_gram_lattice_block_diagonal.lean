-- Prove2me | Theorems.hex_42.hex_36.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_gram_lattice_block_diagonal
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.gram_lattice_block_diagonal
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:01:12.562264+00:00
-- url     : https://prove2.me/theorems/42368a4b-f293-5432-8feb-09258d492ae0
-- title:
--   Trace Integrality: gram lattice block diagonal
-- statement:
--   The Trace Integrality construction uses the gram lattice block diagonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PColSlope.lean#L43-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PColSlope.lean#L43-L78

import Mathlib
import Definitions.hex_23.hex_4a.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PColInf
import Definitions.hex_54.hex_30.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PColSlope
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain MvPolynomial
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.HN Formalism.BasicNotions.SkeletonIndexLemmas Formalism.L2.DIV Formalism.L2.Col Formalism.MainNotions.flipTwoThree Formalism.L2.GlobalTheoryTheory.HLatOps
open Formalism.LFunctionChainParameters.slopeLatticeData (FinPl)
variable {D : D7} {u : D.what₂.Word} (CV : ColVal D u) (hTV : TSpan D.what₂.LL ((D.fm u).lam 0) = VV D.what₂.LL ((D.fm u).lam 0))
open Classical

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.gram_lattice_block_diagonal (Z : ZBasis ((D.fm u).lam 0)) (v : InfinitePlace D.what₂.LL) (i i' : Z.J0) (c c' : (D.mem u).C.cls 0) :
    majAt ((D.fm u).lat 0).b ((D.fm u).lat 0).X v ((coE CV hTV).symm (Pi.single c (Z.basis D.what₂.LL i)))
        ((coE CV hTV).symm (Pi.single c' (Z.basis D.what₂.LL i'))) =
      if c = c' then
        ((LinearMap.toMatrix (Z.basis ℂ) (Z.basis ℂ) (rhoK ((D.fm u).lam 0) (invFr CV v c)))ᴴ *
          (gramZ ((D.fm u).lam 0) Z).map Complex.ofReal *
          LinearMap.toMatrix (Z.basis ℂ) (Z.basis ℂ) (rhoK ((D.fm u).lam 0) (invFr CV v c))) i i'
      else 0 := by sorry
