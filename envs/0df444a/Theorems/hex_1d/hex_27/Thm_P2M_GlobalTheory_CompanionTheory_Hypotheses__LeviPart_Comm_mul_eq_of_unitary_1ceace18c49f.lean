-- Prove2me | Theorems.hex_1d.hex_27.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Comm_mul_eq_of_unitary_1ceace18c49f
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Comm_mul_eq_of_unitary_1ceace18c49f
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:19:52.050611+00:00
-- url     : https://prove2.me/theorems/1d276f29-a62c-59c4-82e3-f7dca5b81bac
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Levi Part Comm mul eq of unitary 1ceace18c49f: P2 M Global Theory Companion Theory Hypotheses  Levi Part Comm mul eq of unitary 1ceace18c49f
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Levi Part Comm mul eq of unitary 1ceace18c49f construction uses the P2 M Global Theory Companion Theory Hypotheses  Levi Part Comm mul eq of unitary 1ceace18c49f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/LeviEqISupParts.lean#L31-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/LeviEqISupParts.lean#L31-L41

import Mathlib
import Definitions.hex_9d.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteDimensionalOfSlices
import Definitions.hex_f0.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LeviEqISupParts
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart
open GlobalTheory.UAut GlobalTheory.AdelicU GlobalTheory.SiegelSet
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.Comm
variable {R : Type} [CommRing R] {m : Type} [Fintype m] [DecidableEq m]

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Comm_mul_eq_of_unitary_1ceace18c49f {s : R →+* R} {g M J : Matrix m m R} (hJ : IsUnit J.det)
    (hg : Formalism.UG.cT s g * J * g = J) (hM : Formalism.UG.cT s M * J = J * M) (h : g * M = M) : M * g = M := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«LeviPart».«Comm».«mul_eq_of_unitary» := P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Comm_mul_eq_of_unitary_1ceace18c49f
