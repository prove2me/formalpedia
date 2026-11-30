-- Prove2me | Theorems.hex_28.hex_4c.Thm_P2M_Formalism_MainNotions_BridgeLemma__exists_lattice_vector_inner_z_one_238af4010bcf
-- name    : P2M_Formalism_MainNotions_BridgeLemma__exists_lattice_vector_inner_z_one_238af4010bcf
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:59:55.647194+00:00
-- url     : https://prove2.me/theorems/284c4c09-856d-53ea-9ea0-512c65d12e75
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  exists lattice vector inner z one 238af4010bcf: P2 M Formalism Main Notions Bridge Lemma  exists lattice vector inner z one 238af4010bcf
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  exists lattice vector inner z one 238af4010bcf construction uses the P2 M Formalism Main Notions Bridge Lemma  exists lattice vector inner z one 238af4010bcf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/InnerMemOneOfMemDualOrthLattice.lean#L26-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/InnerMemOneOfMemDualOrthLattice.lean#L26-L66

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
include he hΛ hu hzΛ hprim hT

theorem P2M_Formalism_MainNotions_BridgeLemma__exists_lattice_vector_inner_z_one_238af4010bcf : ∃ m ∈ Λ ⊓ toO (hS D) (orth (hS D) (Xsp (lf D F0))), (hS D).hT F0.z m = 1 := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«exists_lattice_vector_inner_z_one» := P2M_Formalism_MainNotions_BridgeLemma__exists_lattice_vector_inner_z_one_238af4010bcf
