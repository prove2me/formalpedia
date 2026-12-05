-- Prove2me | Theorems.hex_2a.hex_29.Thm_GlobalTheory_TopExt_exists_ext
-- name    : GlobalTheory.TopExt.exists_ext
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:45:01.935902+00:00
-- url     : https://prove2.me/theorems/2a295a1a-6a16-57a5-bead-b371c65fd960
-- title:
--   Top Ext: exists ext
-- statement:
--   The Top Ext construction uses the exists ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GridTopVertexFramePointTransportLattice.lean#L74-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GridTopVertexFramePointTransportLattice.lean#L74-L86

import Mathlib
import Definitions.hex_60.hex_61.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelNormConstantSpec
import Definitions.hex_36.hex_30.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_EmbRelExistsUnique
import Definitions.hex_1e.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridTopVertexFramePointTransportLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MvPolynomial
open scoped TensorProduct nonZeroDivisors
open GlobalTheory.SignedHC GlobalTheory.ChiGrid Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TopExt
open Formalism.UG GlobalTheory.AutFunCounterexample
variable {D : D7} {A B : HSp D}
local notation "σ" => (D.sp.cm.sig : D.host.E →+* D.host.E)

theorem GlobalTheory.TopExt.exists_ext {F E R : Type} [Field F] [Field E] [Algebra F E] [CommRing R] [Algebra F R] (σ' : E →ₐ[F] E)
    {n r : ℕ} (J : Matrix (Fin n) (Fin n) E) (G : Matrix (Fin r) (Fin r) E) (P : Matrix (Fin n) (Fin r) E)
    (Q : Matrix (Fin r) (Fin n) E) (q1 : J * P = cT (σ' : E →+* E) Q * G) (q2 : cT (σ' : E →+* E) P * J = G * Q)
    (q3 : Q * P = 1) (h : HR R σ' G) :
    ∃ g : HR R σ' J, g.1.1 = 1 + P.map (inclR (F := F) R) * (h.1.1 - 1) * Q.map (inclR (F := F) R) := by sorry
