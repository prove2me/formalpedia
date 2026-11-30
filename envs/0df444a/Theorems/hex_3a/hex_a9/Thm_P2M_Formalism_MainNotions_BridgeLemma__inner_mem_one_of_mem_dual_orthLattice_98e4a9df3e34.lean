-- Prove2me | Theorems.hex_3a.hex_a9.Thm_P2M_Formalism_MainNotions_BridgeLemma__inner_mem_one_of_mem_dual_orthLattice_98e4a9df3e34
-- name    : P2M_Formalism_MainNotions_BridgeLemma__inner_mem_one_of_mem_dual_orthLattice_98e4a9df3e34
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:00:02.461849+00:00
-- url     : https://prove2.me/theorems/3aa90a33-238b-5203-a545-4ae1af3b146f
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  inner mem one of mem dual orth Lattice 98e4a9df3e34: P2 M Formalism Main Notions Bridge Lemma  inner mem one of mem dual orth Lattice 98e4a9df3e34
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  inner mem one of mem dual orth Lattice 98e4a9df3e34 construction uses the P2 M Formalism Main Notions Bridge Lemma  inner mem one of mem dual orth Lattice 98e4a9df3e34 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/InnerMemOneOfMemDualOrthLattice.lean#L87-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/InnerMemOneOfMemDualOrthLattice.lean#L87-L98

import Definitions.hex_f9.hex_32.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_MemSupIsotropicOfDualPairing
import Definitions.hex_c3.hex_7e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_InnerMemOneOfMemDualOrthLattice
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.LatticeGluingRadicals
open scoped nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {u : D.what₂.Word} (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E))
  (he : F0.e = D.sp.hypE) (hz : F0.z = D.zmOf u) (Λ : LatV D)
  (hΛ : Submodule.IsLattice D.host.E Λ) (hu : Formalism.HermitianLatticesTheory.IsUnimodular (hS D).hT Λ) (hzΛ : F0.z ∈ Λ)
  (hprim : ∀ c : D.host.E, c • F0.z ∈ Lsub Λ (lf D F0) → ∃ o : 𝓞 D.host.E, (o : D.host.E) = c)
  (hT : Tu D u ≠ 0)
local notation "t" => ((Tu D u : ℕ) : D.host.E)
include he hz hT

theorem P2M_Formalism_MainNotions_BridgeLemma__inner_mem_one_of_mem_dual_orthLattice_98e4a9df3e34 {m : (hS D).V} (hmΛ : m ∈ Λ) (hm : m ∈ orth (hS D) (Xsp (lf D F0)))
    (hmz : (hS D).hT F0.z m = 0) {w : (D.sp.X 0).V}
    (hw : w ∈ Formalism.HermitianLatticesTheory.dual (D.sp.X 0).hT (L0X D Λ (lf D F0))) :
    (hS D).hT m (D.sp.iXY 0 w) ∈ (1 : Submodule (𝓞 D.host.E) D.host.E) := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«inner_mem_one_of_mem_dual_orthLattice» := P2M_Formalism_MainNotions_BridgeLemma__inner_mem_one_of_mem_dual_orthLattice_98e4a9df3e34
