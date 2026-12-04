-- Prove2me | Theorems.hex_10.hex_bb.Thm_GlobalTheory_OrdDetConj_finite_pos
-- name    : GlobalTheory.OrdDetConj.finite_pos
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T04:46:42.485247+00:00
-- url     : https://prove2.me/theorems/10bb562f-e669-5252-bf58-b51c4464ee37
-- title:
--   Ord Det Conj: finite pos
-- statement:
--   The Ord Det Conj construction uses the finite pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/OrdDetConjFinite.lean#L76-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/OrdDetConjFinite.lean#L76-L95

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_07.hex_c5.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_IndexExponentDegree
import Definitions.hex_f3.hex_09.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EmbHInjective
import Definitions.hex_4b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StandardRankOneLatticeOfLocal
import Definitions.hex_fa.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_OrdDetConjFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions Formalism.L2.Th1.H GlobalTheory.ThetaMove GlobalTheory.IndefiniteRowSideFullHecke.IndexExponentDegree
noncomputable section
open GlobalTheory GlobalTheory.OrdDetConj
open GlobalTheory.CharValCompare
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}

theorem GlobalTheory.OrdDetConj.finite_pos {N : Submodule (𝓞 E) (Sp E n)} (hN : Submodule.IsLattice E N) :
    {Q : HeightOneSpectrum (𝓞 E) | 0 < ordDet Q N}.Finite := by sorry
