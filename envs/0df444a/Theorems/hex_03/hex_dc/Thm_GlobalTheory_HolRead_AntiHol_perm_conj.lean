-- Prove2me | Theorems.hex_03.hex_dc.Thm_GlobalTheory_HolRead_AntiHol_perm_conj
-- name    : GlobalTheory.HolRead.AntiHol.perm_conj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T19:09:27.354697+00:00
-- url     : https://prove2.me/theorems/03dc8957-43aa-5c59-9e3c-dfcac934f47c
-- title:
--   Anti Hol: perm conj
-- statement:
--   The Anti Hol construction uses the perm conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AntiholomorphicExtremalNegativeFirst.lean#L231-L238
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AntiholomorphicExtremalNegativeFirst.lean#L231-L238

import Mathlib
import Definitions.hex_36.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothReal
import Definitions.hex_62.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtremalVectorAnnihilatedStatement
import Definitions.hex_59.hex_09.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HolomorphicDiscreteSeries
import Definitions.hex_96.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntiholomorphicExtremalNegativeFirst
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
variable {D : D7} (θ : InfFam D) (V : HSp D)
variable {V} {S : D.what₂.Tau → SPar} (M : DSModel V S)

theorem GlobalTheory.HolRead.AntiHol.perm_conj {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : IsUnit A) (e : Equiv.Perm (Fin n))
    (W : Matrix (Fin n) (Fin n) ℂ) :
    A⁻¹.submatrix id e * W.submatrix e e * (A⁻¹.submatrix id e)⁻¹ = A⁻¹ * W * A := by sorry
