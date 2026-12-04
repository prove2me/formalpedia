-- Prove2me | Theorems.hex_1d.hex_b7.Thm_GlobalTheory_Mem_Col2_PerConj_mt_law
-- name    : GlobalTheory.Mem.Col2.PerConj.mt_law
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T07:00:23.863827+00:00
-- url     : https://prove2.me/theorems/1db7a488-8488-5d39-a8a4-0b3e9c2ada46
-- title:
--   Per Conj: mt law
-- statement:
--   The Per Conj construction uses the mt law property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CevInjective.lean#L124-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CevInjective.lean#L124-L126

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_8c.hex_86.Def_Formalism_LocalToGlobal_Columns_CoefModB
import Definitions.hex_6f.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CevInjective
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.PerConj
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms Matrix
open scoped ComplexOrder
variable {E K ι : Type} [Field E] [NumberField E] [StarRing E] [Field K] [NumberField K] [StarRing K] [Fintype ι] {R : Ranks}
  {I : ChainIn E K ι R} (Q : PerIn I) (emb : ι → E →+* K) (σ : K →+* ℂ)
variable {Q}

theorem GlobalTheory.Mem.Col2.PerConj.mt_law (hH : ∀ b, Q.H b = ⊤) (F : Q.Mt emb σ) (b : Q.S'.β) (g : Q.S'.G b) (d : Q.S'.D b) :
    F.1 b (g • d) = law Q emb σ b g (F.1 b d) := by sorry
