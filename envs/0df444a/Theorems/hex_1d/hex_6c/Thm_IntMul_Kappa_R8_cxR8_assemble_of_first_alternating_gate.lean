-- Prove2me | Theorems.hex_1d.hex_6c.Thm_IntMul_Kappa_R8_cxR8_assemble_of_first_alternating_gate
-- name    : IntMul.Kappa.R8.cxR8_assemble_of_first_alternating_gate
-- status  : Open
-- author  : @scuba8684
-- created : 2026-11-29T23:34:48.686653+00:00
-- url     : https://prove2.me/theorems/1d6c0633-a58e-5c5a-a8db-1e3bc38a3365
-- title:
--   Round-eight complex program with the first alternating gate supplied
-- statement:
--   Assemble the round-eight complex program around a supplied implementation of the first alternating residual gate in its normalized two-row coordinates. Place that gate on one role, preserve its charged child widths, and construct the surrounding program with the exact remaining histogram, legal role gates, and the required clean-temporary action.
-- source:
--   S. Jain, integer-mult-kappa, https://github.com/Swapnil-jain/integer-mult-kappa/tree/5868dc701a9bec375c9dc5391d992ab3b8c35f3f — README 'Round eight' (complex side: signed reclaim, completed-core sharing; W=12869228, m=576), lean/Round8.lean (cxHist), independent/round8-coreshare/, independent/round8-complex-gate/; interface shape from Prove2me IntMul.Kappa.R6.Cx.cxNetR6G and Def_IntMul_Kappa_RG_Defs (Prop8IfaceH, GClassH); conditional on OpenAI manuscript and Colkitt framework, plus icekylinx normal-form interfaces (PRs #24, #104)

import Definitions.hex_cc.hex_ca.Def_IntMul_Kappa_RG_Defs
import Definitions.hex_5b.hex_d6.Def_IntMul_KappaJainData
import Definitions.hex_1b.hex_f0.Def_IntMul_Kappa_R8_AlternatingTransport
import Definitions.hex_45.hex_dc.Def_IntMul_BinaryQuadraticPhase
open Matrix IntMul.Kappa IntMul.Kappa.R6 IntMul.Kappa.R6.Cx IntMul.Kappa.R6.IL3H
open P8Lift Butterfly CxGaussSigned CxPlaneReuse CxPlaneFourier

theorem IntMul.Kappa.R8.cxR8_assemble_of_first_alternating_gate
    (l : List (HStep Unit (2 + 574)))
    (eL eR : Vector 2 ≃ₗ[Bit] (Fin 2 → Bit)) (ε : ℂ) (dL dR : Vector 2 → ℂ)
    (_phase : ε ^ 4 = 1 ∧ (∀ x, dL x ^ 4 = 1) ∧ (∀ y, dR y ^ 4 = 1))
    (_model : ∀ u v, modelKernel CxH24.firstPlane u v =
      ε * dL u * IntMul.BinaryPhase.tensorKernel (eL u) (eR v) * dR v)
    (_kernel : ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (x y : Addr (2 + 574) κ),
      denListH chEx l ((), x) ((), y) =
        if (∀ i : Fin 574, ∀ c : κ, x (Fin.natAdd 2 i, c) = y (Fin.natAdd 2 i, c)) then
          ∏ c, ε * dL (coords (x (Fin.castAdd 574 (0 : Fin 2), c))
                              (x (Fin.castAdd 574 (1 : Fin 2), c))) *
            IntMul.BinaryPhase.tensorKernel
              (eL (coords (x (Fin.castAdd 574 (0 : Fin 2), c)) (x (Fin.castAdd 574 (1 : Fin 2), c))))
              (eR (coords (y (Fin.castAdd 574 (0 : Fin 2), c)) (y (Fin.castAdd 574 (1 : Fin 2), c)))) *
            dR (coords (y (Fin.castAdd 574 (0 : Fin 2), c)) (y (Fin.castAdd 574 (1 : Fin 2), c)))
        else 0) :
    ∃ (T A : ℕ) (role : Fin 12869228 ⊕ Fin T)
      (before placed after : List (HStep (Fin 12869228 ⊕ Fin T) 576)),
      placed.filterMap HStep.width = l.filterMap HStep.width ∧
      (∀ G, HStep.gate G ∉ placed) ∧
      (∀ (κ : Type) [Fintype κ] [DecidableEq κ]
        (w w' : Fin 12869228 ⊕ Fin T) (x y : Addr 576 κ),
        denListH chEx placed (w, x) (w', y) =
          if w = role ∧ w' = role then denListH chEx l ((), x) ((), y)
          else if w = w' ∧ x = y then 1 else 0) ∧
      (∀ w ∈ (before ++ after).filterMap HStep.width, w < 576) ∧
      (((before ++ after).filterMap HStep.width : List ℕ) : Multiset ℕ) + {2} =
        histMS Jain.cxR8 ∧
      (∀ G, HStep.gate G ∈ before ++ after →
        (∃ as : List NLogN.KFG.Atom, as.length ≤ A ∧
          (∀ a ∈ as, a.Ok (12869228 + T) ∧ a.h ≤ 1) ∧ NLogN.KFG.NoTS as ∧
          G = (NLogN.KFG.gateMat (12869228 + T) as).submatrix
            (roleEqv 12869228 T) (roleEqv 12869228 T)) ∨
        (∃ U : Finset (Fin 12869228 ⊕ Fin T),
          G = Matrix.diagonal fun w => if w ∈ U then -1 else 1)) ∧
      (∀ (κ : Type) [Fintype κ] [DecidableEq κ],
        DataCorrect (W := 12869228) (T := T) (denListH (chEx (κ := κ)) (before ++ placed ++ after))) := by sorry
