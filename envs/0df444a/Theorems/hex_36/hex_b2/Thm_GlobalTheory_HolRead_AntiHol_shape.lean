-- Prove2me | Theorems.hex_36.hex_b2.Thm_GlobalTheory_HolRead_AntiHol_shape
-- name    : GlobalTheory.HolRead.AntiHol.shape
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T19:08:56.834548+00:00
-- url     : https://prove2.me/theorems/36b24763-3a43-5a40-b243-e3de4caae326
-- title:
--   Anti Hol: shape
-- statement:
--   The Anti Hol construction uses the shape property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AntiholomorphicExtremalNegativeFirst.lean#L95-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AntiholomorphicExtremalNegativeFirst.lean#L95-L137

import Mathlib
import Definitions.hex_36.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothReal
import Definitions.hex_62.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtremalVectorAnnihilatedStatement
import Definitions.hex_59.hex_09.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HolomorphicDiscreteSeries
import Definitions.hex_96.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntiholomorphicExtremalNegativeFirst
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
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
open NumberField IsDedekindDomain Matrix MeasureTheory ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT GlobalTheory.HolRead
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HolRead GlobalTheory.HolRead.AntiHol

theorem GlobalTheory.HolRead.AntiHol.shape {R : Ranks} (h : HCParam R) {p q n : ℕ} (hpq : p + q = R.r) {lam : Fin n → ℝ} {ε : Fin n → Bool}
    (he : IsEnum (dualPar (Formalism.L2.NTheta.holPar p q (Formalism.L2.NTheta.kapW h p q))) lam ε) :
    (∀ a, ε a = if (a : ℕ) < q then false else true) ∧
      ∀ c, Formalism.QuantumDeterminants.lowK ε lam (revNeg ε (flipPerm q c)) = -(wtCol h p q c : ℝ) := by sorry
