-- Prove2me | solution 1 for Formalism.L2.DIV.mem_parLev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T04:41:38.196069+00:00
-- url     : https://prove2.me/submissions/54c5dce6-731e-4212-92e3-93c614089eb2

import Definitions.hex_23.hex_b7.Def_Formalism_LocalToGlobal_HermitianColumns_InLocalDiscriminantKernel
import Definitions.hex_7e.hex_41.Def_Formalism_SatakeDualWeyl_DefsCS
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_26.hex_81.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsApprox
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_b8.hex_eb.Def_Formalism_LocalToGlobal_Divisibility_DefGroup
import Theorems.hex_f8.hex_fa.Thm_Formalism_L2_DIV_parLev_UA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.L2.Herm
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] {n : ℕ}
  {LL : Type} [CommRing LL]
variable {hc : CMData F E} {J : Matrix (Fin n) (Fin n) E} {β : GL (Fin n) (E ⊗[F] Af F)} {D : LevDat E LL n}
namespace Formalism.L2.DIV
theorem _root_.solution {x : GL (Fin n) (E ⊗[F] Af F)} :
    x ∈ parLev hc J β D ↔ x ∈ UA hc J ∧ x ∈ St β ∧ (∀ PP ∈ D.Pg, redFn β PP x ∈ blockTri (blkOf D.r D.t)) ∧
      ∀ PP ∈ D.Q, redFn β PP x ∈ blockTri (blk2 D.r) := by
  constructor
  · exact fun h => ⟨parLev_UA h, parLev_St h, fun PP hP => parLev_g h hP, fun PP hP => parLev_q h hP⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨⟨h1, h2⟩, Subgroup.mem_iInf.2 fun PP => Subgroup.mem_iInf.2 fun hP => mem_parah.2 ⟨h2, h3 PP hP⟩⟩,
      Subgroup.mem_iInf.2 fun PP => Subgroup.mem_iInf.2 fun hP => mem_parah.2 ⟨h2, h4 PP hP⟩⟩
end Formalism.L2.DIV
