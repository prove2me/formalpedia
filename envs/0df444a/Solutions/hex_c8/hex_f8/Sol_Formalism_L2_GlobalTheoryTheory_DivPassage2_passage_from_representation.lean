-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.DivPassage2.passage_from_representation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:24:26.449781+00:00
-- url     : https://prove2.me/submissions/e8396b31-9fbe-4251-8429-19218c32f285

import Definitions.hex_57.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_PassageAtBaseSymmetricLevels
import Definitions.hex_92.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_DivPassageP
import Definitions.hex_cc.hex_6b.Def_Formalism_BranchSandwichDivisors_DivFromPassageAndNorm
import Definitions.hex_44.hex_31.Def_Formalism_LocalToGlobal_GlobalTheory_PassageBaseSymmetricLevels
import Theorems.hex_f3.hex_5c.Thm_Formalism_L2_GlobalTheoryTheory_DivPassage2_sizes_from_representation
import Theorems.hex_13.hex_9d.Thm_Formalism_L2_GlobalTheoryTheory_DivPassage2_lines_from_representation
import Theorems.hex_77.hex_97.Thm_Formalism_L2_GlobalTheoryTheory_DivPassage2_transfer_from_representation
import Theorems.hex_6b.hex_a9.Thm_Formalism_L2_GlobalTheoryTheory_DivPassage_passage_from_levels


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.style.haveILetI false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.DivPassage2
open Formalism.L2.Indef Formalism.L2.GlobalTheoryTheory.DivPassage
namespace Formalism.L2.GlobalTheoryTheory.DivPassage2
theorem _root_.solution : PassageFromRep := by
  intro K _ _ _ _ Bs Df0 Df1 N S0 S1 Γ _ _ H0 H1 χ0 χ1 B hF hL hE0 hE1 hS0 hS1 hla hMu hD0 hD1
    hGL hGI hEC hEO hES hEI hEA hDM hXI hNS
  have hRows := lines_from_representation K Γ S0.D S1.D B H0 H1 χ0 χ1 S0.XE S1.XE hL hE0 hE1 hD0 hD1
  obtain ⟨hRk, hDg0, hDg1, hMx⟩ := transfer_from_representation K Γ S0.D S1.D B H0 H1 χ0 χ1 hF hL hRows
    hGL hGI hEC hEO hES hEI hEA hDM hXI hNS
  exact passage_from_levels K Bs Df0 Df1 N S0 S1 (B.amb H0 χ0 H1 χ1) hF hL hE0 hE1 hS0 hS1
    (sizes_from_representation K Γ S0.D S1.D B H0 H1 χ0 χ1 N.la hla) hRk hDg0 hDg1 hMx hMu hRows
end Formalism.L2.GlobalTheoryTheory.DivPassage2
