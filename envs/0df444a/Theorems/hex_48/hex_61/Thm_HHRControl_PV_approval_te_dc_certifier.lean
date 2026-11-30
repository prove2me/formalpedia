-- Prove2me | Theorems.hex_48.hex_61.Thm_HHRControl_PV_approval_te_dc_certifier
-- name    : HHRControl.PV.approval_te_dc_certifier
-- status  : Open
-- author  : @martelus trismortuus
-- created : 2026-11-18T06:13:51.31213+00:00
-- url     : https://prove2.me/theorems/4861a0c2-59b9-4e32-930a-0c324a5e6890
-- title:
--   Polynomial-time certifier for destructive control by partition of voters, approval (TE)
-- statement:
--   Let $C=\{0,\dots,m-1\}$ be the candidates, $c\in C$ the distinguished candidate and $V$ a list of $n$ voters. Each voter casts an approval ballot $A_v\subseteq C$. Say that $(C,c,V)$ satisfies the *approval-TE dethroning criterion* if there are $y,z\ne c$ (possibly equal) with
--
--   $$\#\{v : c\in A_v,\ y\notin A_v,\ z\notin A_v\}\;\le\;\#\{v : c\notin A_v,\ y\in A_v \text{ or } z\in A_v\}.$$
--
--   By the reduction submitted for Theorem 4.21, this holds exactly when $c$ can be made not the unique winner by partition of voters in model TE. The case $y=z$ says that $y$ ties or beats $c$ in total approvals.
--
--   **Claim.** There is a polynomial-time computable function $f$ on instance codes such that: if $(C,c,V)$ satisfies the criterion, $f$ outputs the code of a partition $(V_1,V\setminus V_1)$ under which $c$ is not the unique winner of the two-stage election; otherwise $f$ outputs the code of "control impossible". (The partitions in the proof of the reduction are explicit: each part collects all voters of one type plus a prescribed number of voters of another type.)
-- source:
--   Hemaspaandra, Hemaspaandra & Rothe, Anyone but Him: The Complexity of Precluding an Alternative, Artificial Intelligence 171 (2007), arXiv:cs/0507027v5, p. 19, proof of Theorem 4.21 (model TE)

import Mathlib
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs
import Definitions.hex_2f.hex_84.Def_ProjSchedTW_Complexity_Encoding
import Definitions.hex_84.hex_77.Def_HHRControl_PV_Elections
import Definitions.hex_88.hex_41.Def_HHRControl_PV_Languages

namespace HHRControl.PV

open CookPvsNP ProjSchedTW.Complexity Finset

/-- The certifying algorithm behind destructive control by partition of voters for approval voting in model TE (Theorem 4.21, p. 19)
(Hemaspaandra–Hemaspaandra–Rothe): a polynomial-time function maps the code of every election
satisfying the dethroning criterion to the code of a partition of the voters under which `c` is not
the unique two-stage winner, and every other election code to "control impossible". -/
theorem approval_te_dc_certifier :
    ∃ f : List BSym → List BSym, PolyTimeComputable f ∧
      ∀ (m n : ℕ) (c : Fin m) (P : Fin n → Approval m),
        ((∃ y z : Fin m, y ≠ c ∧ z ≠ c ∧
          (univ.filter fun v => c ∈ P v ∧ y ∉ P v ∧ z ∉ P v).card ≤
            (univ.filter fun v => c ∉ P v ∧ (y ∈ P v ∨ z ∈ P v)).card) →
          ∃ V₁ : Finset (Fin n), twoStage .TE approval P V₁ ≠ {c} ∧
            f (electionCode approval c P) = partitionCode V₁) ∧
        (¬ (∃ y z : Fin m, y ≠ c ∧ z ≠ c ∧
          (univ.filter fun v => c ∈ P v ∧ y ∉ P v ∧ z ∉ P v).card ≤
            (univ.filter fun v => c ∉ P v ∧ (y ∈ P v ∨ z ∈ P v)).card) →
          f (electionCode approval c P) = impossibleCode) := by sorry

end HHRControl.PV
