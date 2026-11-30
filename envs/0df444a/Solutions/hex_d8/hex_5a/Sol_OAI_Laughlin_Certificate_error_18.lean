-- Prove2me | solution 1 for OAI.Laughlin.Certificate.error_18
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-10-28T08:53:49.182759+00:00
-- url     : https://prove2.me/submissions/a84fc16e-b6b4-4f41-b526-c82997efa8d9

import Mathlib
import Definitions.hex_fc.hex_4f.Def_OAIQ047L000
import Theorems.hex_3e.hex_09.Thm_OAI_Laughlin_Certificate_source_error_18_11_1
import Theorems.hex_29.hex_46.Thm_OAI_Laughlin_Certificate_source_error_18_11_11
import Theorems.hex_d0.hex_72.Thm_OAI_Laughlin_Certificate_source_error_18_11_13
import Theorems.hex_c6.hex_8e.Thm_OAI_Laughlin_Certificate_source_error_18_11_15
import Theorems.hex_d0.hex_1d.Thm_OAI_Laughlin_Certificate_source_error_18_11_3
import Theorems.hex_fc.hex_67.Thm_OAI_Laughlin_Certificate_source_error_18_11_5
import Theorems.hex_8b.hex_58.Thm_OAI_Laughlin_Certificate_source_error_18_11_7
import Theorems.hex_b5.hex_56.Thm_OAI_Laughlin_Certificate_source_error_18_11_9
import Theorems.hex_0f.hex_b5.Thm_OAI_Laughlin_Certificate_source_error_18_13_1
import Theorems.hex_20.hex_05.Thm_OAI_Laughlin_Certificate_source_error_18_13_11
import Theorems.hex_68.hex_33.Thm_OAI_Laughlin_Certificate_source_error_18_13_13
import Theorems.hex_6e.hex_0c.Thm_OAI_Laughlin_Certificate_source_error_18_13_15
import Theorems.hex_66.hex_27.Thm_OAI_Laughlin_Certificate_source_error_18_13_3
import Theorems.hex_9a.hex_d6.Thm_OAI_Laughlin_Certificate_source_error_18_13_5
import Theorems.hex_1a.hex_9c.Thm_OAI_Laughlin_Certificate_source_error_18_13_7
import Theorems.hex_7b.hex_58.Thm_OAI_Laughlin_Certificate_source_error_18_13_9
import Theorems.hex_b3.hex_f2.Thm_OAI_Laughlin_Certificate_source_error_18_15_1
import Theorems.hex_4c.hex_ed.Thm_OAI_Laughlin_Certificate_source_error_18_15_11
import Theorems.hex_e5.hex_a2.Thm_OAI_Laughlin_Certificate_source_error_18_15_13
import Theorems.hex_a0.hex_33.Thm_OAI_Laughlin_Certificate_source_error_18_15_15
import Theorems.hex_fb.hex_1f.Thm_OAI_Laughlin_Certificate_source_error_18_15_3
import Theorems.hex_ef.hex_bf.Thm_OAI_Laughlin_Certificate_source_error_18_15_5
import Theorems.hex_44.hex_41.Thm_OAI_Laughlin_Certificate_source_error_18_15_7
import Theorems.hex_6d.hex_17.Thm_OAI_Laughlin_Certificate_source_error_18_15_9
import Theorems.hex_34.hex_d5.Thm_OAI_Laughlin_Certificate_source_error_18_17_1
import Theorems.hex_a1.hex_be.Thm_OAI_Laughlin_Certificate_source_error_18_17_11
import Theorems.hex_ac.hex_64.Thm_OAI_Laughlin_Certificate_source_error_18_17_13
import Theorems.hex_7f.hex_7a.Thm_OAI_Laughlin_Certificate_source_error_18_17_15
import Theorems.hex_87.hex_b8.Thm_OAI_Laughlin_Certificate_source_error_18_17_3
import Theorems.hex_c7.hex_23.Thm_OAI_Laughlin_Certificate_source_error_18_17_5
import Theorems.hex_12.hex_0b.Thm_OAI_Laughlin_Certificate_source_error_18_17_7
import Theorems.hex_3c.hex_2c.Thm_OAI_Laughlin_Certificate_source_error_18_17_9
import Theorems.hex_d9.hex_58.Thm_OAI_Laughlin_Certificate_source_error_18_1_11
import Theorems.hex_1e.hex_a8.Thm_OAI_Laughlin_Certificate_source_error_18_1_13
import Theorems.hex_76.hex_e5.Thm_OAI_Laughlin_Certificate_source_error_18_1_15
import Theorems.hex_44.hex_86.Thm_OAI_Laughlin_Certificate_source_error_18_3_1
import Theorems.hex_c8.hex_6b.Thm_OAI_Laughlin_Certificate_source_error_18_3_11
import Theorems.hex_57.hex_7a.Thm_OAI_Laughlin_Certificate_source_error_18_3_13
import Theorems.hex_9a.hex_82.Thm_OAI_Laughlin_Certificate_source_error_18_5_1
import Theorems.hex_27.hex_e7.Thm_OAI_Laughlin_Certificate_source_error_18_5_11
import Theorems.hex_56.hex_7f.Thm_OAI_Laughlin_Certificate_source_error_18_5_13
import Theorems.hex_b6.hex_4b.Thm_OAI_Laughlin_Certificate_source_error_18_5_15
import Theorems.hex_1b.hex_18.Thm_OAI_Laughlin_Certificate_source_error_18_5_3
import Theorems.hex_12.hex_42.Thm_OAI_Laughlin_Certificate_source_error_18_7_1
import Theorems.hex_17.hex_c3.Thm_OAI_Laughlin_Certificate_source_error_18_7_11
import Theorems.hex_08.hex_03.Thm_OAI_Laughlin_Certificate_source_error_18_7_13
import Theorems.hex_bc.hex_79.Thm_OAI_Laughlin_Certificate_source_error_18_7_15
import Theorems.hex_b2.hex_b3.Thm_OAI_Laughlin_Certificate_source_error_18_7_3
import Theorems.hex_be.hex_fa.Thm_OAI_Laughlin_Certificate_source_error_18_7_5
import Theorems.hex_53.hex_c5.Thm_OAI_Laughlin_Certificate_source_error_18_9_1
import Theorems.hex_bf.hex_43.Thm_OAI_Laughlin_Certificate_source_error_18_9_13
import Theorems.hex_b1.hex_4f.Thm_OAI_Laughlin_Certificate_source_error_18_9_15
import Theorems.hex_11.hex_b2.Thm_OAI_Laughlin_Certificate_source_error_18_9_3
import Theorems.hex_cc.hex_10.Thm_OAI_Laughlin_Certificate_source_error_18_9_5
import Theorems.hex_79.hex_d5.Thm_OAI_Laughlin_Certificate_source_error_18_9_7

section
-- module Solutions.OAIQ047_LA.Laughlin_FiniteFlux_ComputeRow0101Batch18
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate

theorem computeRow_18_1_1_0 : RowCompute.yRowIntegralFast 18 1 1 (RowCompute.rows[0]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_1_1_1 : RowCompute.yRowIntegralFast 18 1 1 (RowCompute.rows[1]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_1_1_2 : RowCompute.yRowIntegralFast 18 1 1 (RowCompute.rows[2]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_1_1_3 : RowCompute.yRowIntegralFast 18 1 1 (RowCompute.rows[3]!) =
    (488517352506776854351471333488064411684469740878388348846080000000000 : ℤ) := by
  decide +kernel

theorem computeRow_18_1_1_4 : RowCompute.yRowIntegralFast 18 1 1 (RowCompute.rows[4]!) =
    (-7998368097532525982314092239042960248360901382295057606901760000000 : ℤ) := by
  decide +kernel

theorem computeRow_18_1_1_5 : RowCompute.yRowIntegralFast 18 1 1 (RowCompute.rows[5]!) =
    (-58831797121326287665407308499635892842372089115964308717568000000000 : ℤ) := by
  decide +kernel

theorem computeRow_18_1_1_6 : RowCompute.yRowIntegralFast 18 1 1 (RowCompute.rows[6]!) =
    (-324566045567467836992432440349666875526106904329068095356272640000000 : ℤ) := by
  decide +kernel

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ047_LA.Laughlin_FiniteFlux_ComputeRow0103Batch18
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate

theorem computeRow_18_1_3_0 : RowCompute.yRowIntegralFast 18 1 3 (RowCompute.rows[0]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_1_3_1 : RowCompute.yRowIntegralFast 18 1 3 (RowCompute.rows[1]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_1_3_2 : RowCompute.yRowIntegralFast 18 1 3 (RowCompute.rows[2]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_1_3_3 : RowCompute.yRowIntegralFast 18 1 3 (RowCompute.rows[3]!) =
    (-32739433752809365297490077132777079197988933689081507872768000000000 : ℤ) := by
  decide +kernel

theorem computeRow_18_1_3_4 : RowCompute.yRowIntegralFast 18 1 3 (RowCompute.rows[4]!) =
    (-10391095881019801971463636148333133357576371940039200908247040000000 : ℤ) := by
  decide +kernel

theorem computeRow_18_1_3_5 : RowCompute.yRowIntegralFast 18 1 3 (RowCompute.rows[5]!) =
    (12735824208224635583009624803859630278721605578695315910819840000000 : ℤ) := by
  decide +kernel

theorem computeRow_18_1_3_6 : RowCompute.yRowIntegralFast 18 1 3 (RowCompute.rows[6]!) =
    (15131098075558898272378996039542172373346985606510890807459840000000 : ℤ) := by
  decide +kernel

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ047_LA.Laughlin_FiniteFlux_ComputeRow0105Batch18
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate

theorem computeRow_18_1_5_0 : RowCompute.yRowIntegralFast 18 1 5 (RowCompute.rows[0]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_1_5_1 : RowCompute.yRowIntegralFast 18 1 5 (RowCompute.rows[1]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_1_5_2 : RowCompute.yRowIntegralFast 18 1 5 (RowCompute.rows[2]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_1_5_3 : RowCompute.yRowIntegralFast 18 1 5 (RowCompute.rows[3]!) =
    (-3123799936588345062685650860086336953714915006812623208448000000000 : ℤ) := by
  decide +kernel

theorem computeRow_18_1_5_4 : RowCompute.yRowIntegralFast 18 1 5 (RowCompute.rows[4]!) =
    (6683528416975352151818856769453565650472080187165694649958400000000 : ℤ) := by
  decide +kernel

theorem computeRow_18_1_5_5 : RowCompute.yRowIntegralFast 18 1 5 (RowCompute.rows[5]!) =
    (-6725457433001462907991146403369888474628448731092699683225600000000 : ℤ) := by
  decide +kernel

theorem computeRow_18_1_5_6 : RowCompute.yRowIntegralFast 18 1 5 (RowCompute.rows[6]!) =
    (7452554703016731152390792112601969200539794309753517742489600000000 : ℤ) := by
  decide +kernel

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ047_LA.Laughlin_FiniteFlux_ComputeRow0107Batch18
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate

theorem computeRow_18_1_7_0 : RowCompute.yRowIntegralFast 18 1 7 (RowCompute.rows[0]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_1_7_1 : RowCompute.yRowIntegralFast 18 1 7 (RowCompute.rows[1]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_1_7_2 : RowCompute.yRowIntegralFast 18 1 7 (RowCompute.rows[2]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_1_7_3 : RowCompute.yRowIntegralFast 18 1 7 (RowCompute.rows[3]!) =
    (2425567526265985211907060015338502421708041308755678199808000000000 : ℤ) := by
  decide +kernel

theorem computeRow_18_1_7_4 : RowCompute.yRowIntegralFast 18 1 7 (RowCompute.rows[4]!) =
    (-4057274120701817000490480771457250003402168592858683434598400000000 : ℤ) := by
  decide +kernel

theorem computeRow_18_1_7_5 : RowCompute.yRowIntegralFast 18 1 7 (RowCompute.rows[5]!) =
    (5679155159123967805083748198634754480164863752684481963622400000000 : ℤ) := by
  decide +kernel

theorem computeRow_18_1_7_6 : RowCompute.yRowIntegralFast 18 1 7 (RowCompute.rows[6]!) =
    (-6546767101803403784311213993173282881277013214969919543705600000000 : ℤ) := by
  decide +kernel

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ047_LA.Laughlin_FiniteFlux_ComputeRow0109Batch18
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate

theorem computeRow_18_1_9_0 : RowCompute.yRowIntegralFast 18 1 9 (RowCompute.rows[0]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_1_9_1 : RowCompute.yRowIntegralFast 18 1 9 (RowCompute.rows[1]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_1_9_2 : RowCompute.yRowIntegralFast 18 1 9 (RowCompute.rows[2]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_1_9_3 : RowCompute.yRowIntegralFast 18 1 9 (RowCompute.rows[3]!) =
    (4160415451472741227152781385791990432599077037929629797580800000000 : ℤ) := by
  decide +kernel

theorem computeRow_18_1_9_4 : RowCompute.yRowIntegralFast 18 1 9 (RowCompute.rows[4]!) =
    (2328732422435699067534402660135560713973788645123539515473920000000 : ℤ) := by
  decide +kernel

theorem computeRow_18_1_9_5 : RowCompute.yRowIntegralFast 18 1 9 (RowCompute.rows[5]!) =
    (-5735096563355209224691998384230099545157634374946603128586240000000 : ℤ) := by
  decide +kernel

theorem computeRow_18_1_9_6 : RowCompute.yRowIntegralFast 18 1 9 (RowCompute.rows[6]!) =
    (2688235473072387022157429679682846870915838919368686404894720000000 : ℤ) := by
  decide +kernel

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ047_LA.Laughlin_FiniteFlux_ComputeRow0117Batch18
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate

theorem computeRow_18_1_17_0 : RowCompute.yRowIntegralFast 18 1 17 (RowCompute.rows[0]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_1_17_1 : RowCompute.yRowIntegralFast 18 1 17 (RowCompute.rows[1]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_1_17_2 : RowCompute.yRowIntegralFast 18 1 17 (RowCompute.rows[2]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_1_17_3 : RowCompute.yRowIntegralFast 18 1 17 (RowCompute.rows[3]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_1_17_4 : RowCompute.yRowIntegralFast 18 1 17 (RowCompute.rows[4]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_1_17_5 : RowCompute.yRowIntegralFast 18 1 17 (RowCompute.rows[5]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_1_17_6 : RowCompute.yRowIntegralFast 18 1 17 (RowCompute.rows[6]!) =
    (0 : ℤ) := by
  decide +kernel

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ047_LA.Laughlin_FiniteFlux_ComputeRow0303Batch18
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate

theorem computeRow_18_3_3_0 : RowCompute.yRowIntegralFast 18 3 3 (RowCompute.rows[0]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_3_3_1 : RowCompute.yRowIntegralFast 18 3 3 (RowCompute.rows[1]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_3_3_2 : RowCompute.yRowIntegralFast 18 3 3 (RowCompute.rows[2]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_3_3_3 : RowCompute.yRowIntegralFast 18 3 3 (RowCompute.rows[3]!) =
    (2194129884955773033513251813711072761185804836452069854412800000000 : ℤ) := by
  decide +kernel

theorem computeRow_18_3_3_4 : RowCompute.yRowIntegralFast 18 3 3 (RowCompute.rows[4]!) =
    (4821186290688513613142061785348942676965212083205359292907520000000 : ℤ) := by
  decide +kernel

theorem computeRow_18_3_3_5 : RowCompute.yRowIntegralFast 18 3 3 (RowCompute.rows[5]!) =
    (-2433089793316181611759557158715663473574467808623819678023680000000 : ℤ) := by
  decide +kernel

theorem computeRow_18_3_3_6 : RowCompute.yRowIntegralFast 18 3 3 (RowCompute.rows[6]!) =
    (-1004703166911495750217227591795406652837281095779366920519680000000 : ℤ) := by
  decide +kernel

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ047_LA.Laughlin_FiniteFlux_ComputeRow0305Batch18
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate

theorem computeRow_18_3_5_0 : RowCompute.yRowIntegralFast 18 3 5 (RowCompute.rows[0]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_3_5_1 : RowCompute.yRowIntegralFast 18 3 5 (RowCompute.rows[1]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_3_5_2 : RowCompute.yRowIntegralFast 18 3 5 (RowCompute.rows[2]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_3_5_3 : RowCompute.yRowIntegralFast 18 3 5 (RowCompute.rows[3]!) =
    (209350682337421126217840170422250234048077825476374875340800000000 : ℤ) := by
  decide +kernel

theorem computeRow_18_3_5_4 : RowCompute.yRowIntegralFast 18 3 5 (RowCompute.rows[4]!) =
    (-2357092095590301015086669352852369366391814013966920712192000000000 : ℤ) := by
  decide +kernel

theorem computeRow_18_3_5_5 : RowCompute.yRowIntegralFast 18 3 5 (RowCompute.rows[5]!) =
    (1189582563314597607539004490231781601848861475212645262950400000000 : ℤ) := by
  decide +kernel

theorem computeRow_18_3_5_6 : RowCompute.yRowIntegralFast 18 3 5 (RowCompute.rows[6]!) =
    (-272192873756968449223065447501077696144501123224773958041600000000 : ℤ) := by
  decide +kernel

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ047_LA.Laughlin_FiniteFlux_ComputeRow0307Batch18
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate

theorem computeRow_18_3_7_0 : RowCompute.yRowIntegralFast 18 3 7 (RowCompute.rows[0]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_3_7_1 : RowCompute.yRowIntegralFast 18 3 7 (RowCompute.rows[1]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_3_7_2 : RowCompute.yRowIntegralFast 18 3 7 (RowCompute.rows[2]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_3_7_3 : RowCompute.yRowIntegralFast 18 3 7 (RowCompute.rows[3]!) =
    (-162556574360476357347831047520464467712985549563899989196800000000 : ℤ) := by
  decide +kernel

theorem computeRow_18_3_7_4 : RowCompute.yRowIntegralFast 18 3 7 (RowCompute.rows[4]!) =
    (1306878302801708168697189333460700861789659261838468264755200000000 : ℤ) := by
  decide +kernel

theorem computeRow_18_3_7_5 : RowCompute.yRowIntegralFast 18 3 7 (RowCompute.rows[5]!) =
    (-998906675911548213303276078478825419131941341931602601574400000000 : ℤ) := by
  decide +kernel

theorem computeRow_18_3_7_6 : RowCompute.yRowIntegralFast 18 3 7 (RowCompute.rows[6]!) =
    (356396224465167616433498686611504359563548091582295467622400000000 : ℤ) := by
  decide +kernel

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ047_LA.Laughlin_FiniteFlux_ComputeRow0309Batch18
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate

theorem computeRow_18_3_9_0 : RowCompute.yRowIntegralFast 18 3 9 (RowCompute.rows[0]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_3_9_1 : RowCompute.yRowIntegralFast 18 3 9 (RowCompute.rows[1]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_3_9_2 : RowCompute.yRowIntegralFast 18 3 9 (RowCompute.rows[2]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_3_9_3 : RowCompute.yRowIntegralFast 18 3 9 (RowCompute.rows[3]!) =
    (-278822533854141319223524445291904440940316024343493271879680000000 : ℤ) := by
  decide +kernel

theorem computeRow_18_3_9_4 : RowCompute.yRowIntegralFast 18 3 9 (RowCompute.rows[4]!) =
    (-712514643350712290961521321088977816048533738523097531678720000000 : ℤ) := by
  decide +kernel

theorem computeRow_18_3_9_5 : RowCompute.yRowIntegralFast 18 3 9 (RowCompute.rows[5]!) =
    (1025923914400904705797327238641863883627114592833187107307520000000 : ℤ) := by
  decide +kernel

theorem computeRow_18_3_9_6 : RowCompute.yRowIntegralFast 18 3 9 (RowCompute.rows[6]!) =
    (-242627861487244682759315380457177951089165954749209467944960000000 : ℤ) := by
  decide +kernel

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ047_LA.Laughlin_FiniteFlux_ComputeRow0315Batch18
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate

theorem computeRow_18_3_15_0 : RowCompute.yRowIntegralFast 18 3 15 (RowCompute.rows[0]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_3_15_1 : RowCompute.yRowIntegralFast 18 3 15 (RowCompute.rows[1]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_3_15_2 : RowCompute.yRowIntegralFast 18 3 15 (RowCompute.rows[2]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_3_15_3 : RowCompute.yRowIntegralFast 18 3 15 (RowCompute.rows[3]!) =
    (-2471475073625863244537696489118103932990271721636882703974400000000 : ℤ) := by
  decide +kernel

theorem computeRow_18_3_15_4 : RowCompute.yRowIntegralFast 18 3 15 (RowCompute.rows[4]!) =
    (-412291570329203843684767431523414068260847216883815520665600000000 : ℤ) := by
  decide +kernel

theorem computeRow_18_3_15_5 : RowCompute.yRowIntegralFast 18 3 15 (RowCompute.rows[5]!) =
    (508971330639704987416059012123658904489565355989050327040000000000 : ℤ) := by
  decide +kernel

theorem computeRow_18_3_15_6 : RowCompute.yRowIntegralFast 18 3 15 (RowCompute.rows[6]!) =
    (-616764635354810670385402121524764633353833292907045244108800000000 : ℤ) := by
  decide +kernel

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ047_LA.Laughlin_FiniteFlux_ComputeRow0317Batch18
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate

theorem computeRow_18_3_17_0 : RowCompute.yRowIntegralFast 18 3 17 (RowCompute.rows[0]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_3_17_1 : RowCompute.yRowIntegralFast 18 3 17 (RowCompute.rows[1]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_3_17_2 : RowCompute.yRowIntegralFast 18 3 17 (RowCompute.rows[2]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_3_17_3 : RowCompute.yRowIntegralFast 18 3 17 (RowCompute.rows[3]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_3_17_4 : RowCompute.yRowIntegralFast 18 3 17 (RowCompute.rows[4]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_3_17_5 : RowCompute.yRowIntegralFast 18 3 17 (RowCompute.rows[5]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_3_17_6 : RowCompute.yRowIntegralFast 18 3 17 (RowCompute.rows[6]!) =
    (0 : ℤ) := by
  decide +kernel

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ047_LA.Laughlin_FiniteFlux_ComputeRow0505Batch18
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate

theorem computeRow_18_5_5_0 : RowCompute.yRowIntegralFast 18 5 5 (RowCompute.rows[0]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_5_5_1 : RowCompute.yRowIntegralFast 18 5 5 (RowCompute.rows[1]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_5_5_2 : RowCompute.yRowIntegralFast 18 5 5 (RowCompute.rows[2]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_5_5_3 : RowCompute.yRowIntegralFast 18 5 5 (RowCompute.rows[3]!) =
    (19974983475523484257370744875579175452114478298655673548800000000 : ℤ) := by
  decide +kernel

theorem computeRow_18_5_5_4 : RowCompute.yRowIntegralFast 18 5 5 (RowCompute.rows[4]!) =
    (1091886612276083524860339809456485877787217053384500576256000000000 : ℤ) := by
  decide +kernel

theorem computeRow_18_5_5_5 : RowCompute.yRowIntegralFast 18 5 5 (RowCompute.rows[5]!) =
    (-475120516709919719459884399020314847339899260196704223232000000000 : ℤ) := by
  decide +kernel

theorem computeRow_18_5_5_6 : RowCompute.yRowIntegralFast 18 5 5 (RowCompute.rows[6]!) =
    (-171811325105132356936636670222354874147940222592996081664000000000 : ℤ) := by
  decide +kernel

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ047_LA.Laughlin_FiniteFlux_ComputeRow0507Batch18
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate

theorem computeRow_18_5_7_0 : RowCompute.yRowIntegralFast 18 5 7 (RowCompute.rows[0]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_5_7_1 : RowCompute.yRowIntegralFast 18 5 7 (RowCompute.rows[1]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_5_7_2 : RowCompute.yRowIntegralFast 18 5 7 (RowCompute.rows[2]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_5_7_3 : RowCompute.yRowIntegralFast 18 5 7 (RowCompute.rows[3]!) =
    (-15510171022298176055551547059948157780193099061715061964800000000 : ℤ) := by
  decide +kernel

theorem computeRow_18_5_7_4 : RowCompute.yRowIntegralFast 18 5 7 (RowCompute.rows[4]!) =
    (-607901280537488133482005031703922543569220915761933975552000000000 : ℤ) := by
  decide +kernel

theorem computeRow_18_5_7_5 : RowCompute.yRowIntegralFast 18 5 7 (RowCompute.rows[5]!) =
    (336112232288991623907294794644080357833527879709057089536000000000 : ℤ) := by
  decide +kernel

theorem computeRow_18_5_7_6 : RowCompute.yRowIntegralFast 18 5 7 (RowCompute.rows[6]!) =
    (110646038379848084743733740551788644690222210936048346726400000000 : ℤ) := by
  decide +kernel

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ047_LA.Laughlin_FiniteFlux_ComputeRow0509Batch18
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate

theorem computeRow_18_5_9_0 : RowCompute.yRowIntegralFast 18 5 9 (RowCompute.rows[0]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_5_9_1 : RowCompute.yRowIntegralFast 18 5 9 (RowCompute.rows[1]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_5_9_2 : RowCompute.yRowIntegralFast 18 5 9 (RowCompute.rows[2]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_5_9_3 : RowCompute.yRowIntegralFast 18 5 9 (RowCompute.rows[3]!) =
    (-26603569876898961378111058812776285509469269319945268756480000000 : ℤ) := by
  decide +kernel

theorem computeRow_18_5_9_4 : RowCompute.yRowIntegralFast 18 5 9 (RowCompute.rows[4]!) =
    (340173206945642133365703098144514960477559831982410353868800000000 : ℤ) := by
  decide +kernel

theorem computeRow_18_5_9_5 : RowCompute.yRowIntegralFast 18 5 9 (RowCompute.rows[5]!) =
    (-309425863220305202286069746139413908418355885985418654515200000000 : ℤ) := by
  decide +kernel

theorem computeRow_18_5_9_6 : RowCompute.yRowIntegralFast 18 5 9 (RowCompute.rows[6]!) =
    (-4167603397330713018371458648300945107866049429621146910720000000 : ℤ) := by
  decide +kernel

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ047_LA.Laughlin_FiniteFlux_ComputeRow0517Batch18
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate

theorem computeRow_18_5_17_0 : RowCompute.yRowIntegralFast 18 5 17 (RowCompute.rows[0]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_5_17_1 : RowCompute.yRowIntegralFast 18 5 17 (RowCompute.rows[1]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_5_17_2 : RowCompute.yRowIntegralFast 18 5 17 (RowCompute.rows[2]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_5_17_3 : RowCompute.yRowIntegralFast 18 5 17 (RowCompute.rows[3]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_5_17_4 : RowCompute.yRowIntegralFast 18 5 17 (RowCompute.rows[4]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_5_17_5 : RowCompute.yRowIntegralFast 18 5 17 (RowCompute.rows[5]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_5_17_6 : RowCompute.yRowIntegralFast 18 5 17 (RowCompute.rows[6]!) =
    (0 : ℤ) := by
  decide +kernel

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ047_LA.Laughlin_FiniteFlux_ComputeRow0707Batch18
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate

theorem computeRow_18_7_7_0 : RowCompute.yRowIntegralFast 18 7 7 (RowCompute.rows[0]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_7_7_1 : RowCompute.yRowIntegralFast 18 7 7 (RowCompute.rows[1]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_7_7_2 : RowCompute.yRowIntegralFast 18 7 7 (RowCompute.rows[2]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_7_7_3 : RowCompute.yRowIntegralFast 18 7 7 (RowCompute.rows[3]!) =
    (12043334375506087960095259897264379713164836392288439500800000000 : ℤ) := by
  decide +kernel

theorem computeRow_18_7_7_4 : RowCompute.yRowIntegralFast 18 7 7 (RowCompute.rows[4]!) =
    (352167290466467439249257457301157663143757762055691567104000000000 : ℤ) := by
  decide +kernel

theorem computeRow_18_7_7_5 : RowCompute.yRowIntegralFast 18 7 7 (RowCompute.rows[5]!) =
    (-179447876161610960300650057398263117382508412390558662656000000000 : ℤ) := by
  decide +kernel

theorem computeRow_18_7_7_6 : RowCompute.yRowIntegralFast 18 7 7 (RowCompute.rows[6]!) =
    (-101306246804910892163748363349002095901641159996884176076800000000 : ℤ) := by
  decide +kernel

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ047_LA.Laughlin_FiniteFlux_ComputeRow0709Batch18
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate

theorem computeRow_18_7_9_0 : RowCompute.yRowIntegralFast 18 7 9 (RowCompute.rows[0]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_7_9_1 : RowCompute.yRowIntegralFast 18 7 9 (RowCompute.rows[1]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_7_9_2 : RowCompute.yRowIntegralFast 18 7 9 (RowCompute.rows[2]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_7_9_3 : RowCompute.yRowIntegralFast 18 7 9 (RowCompute.rows[3]!) =
    (20657134415153714706611772031524190184394091271053985710080000000 : ℤ) := by
  decide +kernel

theorem computeRow_18_7_9_4 : RowCompute.yRowIntegralFast 18 7 9 (RowCompute.rows[4]!) =
    (-206383190675429979486470591454701113767300621287922912460800000000 : ℤ) := by
  decide +kernel

theorem computeRow_18_7_9_5 : RowCompute.yRowIntegralFast 18 7 9 (RowCompute.rows[5]!) =
    (119594313472132407553312160541546505821985912427780033740800000000 : ℤ) := by
  decide +kernel

theorem computeRow_18_7_9_6 : RowCompute.yRowIntegralFast 18 7 9 (RowCompute.rows[6]!) =
    (32740300979682632554106903535120991356332520021689074974720000000 : ℤ) := by
  decide +kernel

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ047_LA.Laughlin_FiniteFlux_ComputeRow0717Batch18
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate

theorem computeRow_18_7_17_0 : RowCompute.yRowIntegralFast 18 7 17 (RowCompute.rows[0]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_7_17_1 : RowCompute.yRowIntegralFast 18 7 17 (RowCompute.rows[1]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_7_17_2 : RowCompute.yRowIntegralFast 18 7 17 (RowCompute.rows[2]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_7_17_3 : RowCompute.yRowIntegralFast 18 7 17 (RowCompute.rows[3]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_7_17_4 : RowCompute.yRowIntegralFast 18 7 17 (RowCompute.rows[4]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_7_17_5 : RowCompute.yRowIntegralFast 18 7 17 (RowCompute.rows[5]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_7_17_6 : RowCompute.yRowIntegralFast 18 7 17 (RowCompute.rows[6]!) =
    (0 : ℤ) := by
  decide +kernel

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ047_LA.Laughlin_FiniteFlux_ComputeRow0909Batch18
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate

theorem computeRow_18_9_9_0 : RowCompute.yRowIntegralFast 18 9 9 (RowCompute.rows[0]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_9_9_1 : RowCompute.yRowIntegralFast 18 9 9 (RowCompute.rows[1]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_9_9_2 : RowCompute.yRowIntegralFast 18 9 9 (RowCompute.rows[2]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_9_9_3 : RowCompute.yRowIntegralFast 18 9 9 (RowCompute.rows[3]!) =
    (35431815553804748336650779899195441306438953745727784747008000000 : ℤ) := by
  decide +kernel

theorem computeRow_18_9_9_4 : RowCompute.yRowIntegralFast 18 9 9 (RowCompute.rows[4]!) =
    (121771990883001243774743485404998971432028796967400830402560000000 : ℤ) := by
  decide +kernel

theorem computeRow_18_9_9_5 : RowCompute.yRowIntegralFast 18 9 9 (RowCompute.rows[5]!) =
    (-29502926882678300531739290542715273197319947598024367144960000000 : ℤ) := by
  decide +kernel

theorem computeRow_18_9_9_6 : RowCompute.yRowIntegralFast 18 9 9 (RowCompute.rows[6]!) =
    (-24022323602925135411806141474787960168898652086808145297408000000 : ℤ) := by
  decide +kernel

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ047_LA.Laughlin_FiniteFlux_ComputeRow0911Batch18
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate

theorem computeRow_18_9_11_0 : RowCompute.yRowIntegralFast 18 9 11 (RowCompute.rows[0]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_9_11_1 : RowCompute.yRowIntegralFast 18 9 11 (RowCompute.rows[1]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_9_11_2 : RowCompute.yRowIntegralFast 18 9 11 (RowCompute.rows[2]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_9_11_3 : RowCompute.yRowIntegralFast 18 9 11 (RowCompute.rows[3]!) =
    (-113066304142219162531971167398400183495050362055305210101760000000 : ℤ) := by
  decide +kernel

theorem computeRow_18_9_11_4 : RowCompute.yRowIntegralFast 18 9 11 (RowCompute.rows[4]!) =
    (9722224237318389426566812765486315722776751520870217809920000000 : ℤ) := by
  decide +kernel

theorem computeRow_18_9_11_5 : RowCompute.yRowIntegralFast 18 9 11 (RowCompute.rows[5]!) =
    (-68785200366988965146746796720550339950994692948603059568640000000 : ℤ) := by
  decide +kernel

theorem computeRow_18_9_11_6 : RowCompute.yRowIntegralFast 18 9 11 (RowCompute.rows[6]!) =
    (-4477051771241599938187513959087875448187974323807579013120000000 : ℤ) := by
  decide +kernel

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ047_LA.Laughlin_FiniteFlux_ComputeRow0917Batch18
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate

theorem computeRow_18_9_17_0 : RowCompute.yRowIntegralFast 18 9 17 (RowCompute.rows[0]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_9_17_1 : RowCompute.yRowIntegralFast 18 9 17 (RowCompute.rows[1]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_9_17_2 : RowCompute.yRowIntegralFast 18 9 17 (RowCompute.rows[2]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_9_17_3 : RowCompute.yRowIntegralFast 18 9 17 (RowCompute.rows[3]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_9_17_4 : RowCompute.yRowIntegralFast 18 9 17 (RowCompute.rows[4]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_9_17_5 : RowCompute.yRowIntegralFast 18 9 17 (RowCompute.rows[5]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_9_17_6 : RowCompute.yRowIntegralFast 18 9 17 (RowCompute.rows[6]!) =
    (0 : ℤ) := by
  decide +kernel

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ047_LA.Laughlin_FiniteFlux_ComputeRow1117Batch18
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate

theorem computeRow_18_11_17_0 : RowCompute.yRowIntegralFast 18 11 17 (RowCompute.rows[0]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_11_17_1 : RowCompute.yRowIntegralFast 18 11 17 (RowCompute.rows[1]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_11_17_2 : RowCompute.yRowIntegralFast 18 11 17 (RowCompute.rows[2]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_11_17_3 : RowCompute.yRowIntegralFast 18 11 17 (RowCompute.rows[3]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_11_17_4 : RowCompute.yRowIntegralFast 18 11 17 (RowCompute.rows[4]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_11_17_5 : RowCompute.yRowIntegralFast 18 11 17 (RowCompute.rows[5]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_11_17_6 : RowCompute.yRowIntegralFast 18 11 17 (RowCompute.rows[6]!) =
    (0 : ℤ) := by
  decide +kernel

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ047_LA.Laughlin_FiniteFlux_ComputeRow1317Batch18
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate

theorem computeRow_18_13_17_0 : RowCompute.yRowIntegralFast 18 13 17 (RowCompute.rows[0]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_13_17_1 : RowCompute.yRowIntegralFast 18 13 17 (RowCompute.rows[1]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_13_17_2 : RowCompute.yRowIntegralFast 18 13 17 (RowCompute.rows[2]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_13_17_3 : RowCompute.yRowIntegralFast 18 13 17 (RowCompute.rows[3]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_13_17_4 : RowCompute.yRowIntegralFast 18 13 17 (RowCompute.rows[4]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_13_17_5 : RowCompute.yRowIntegralFast 18 13 17 (RowCompute.rows[5]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_13_17_6 : RowCompute.yRowIntegralFast 18 13 17 (RowCompute.rows[6]!) =
    (0 : ℤ) := by
  decide +kernel

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ047_LA.Laughlin_FiniteFlux_ComputeRow1517Batch18
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate

theorem computeRow_18_15_17_0 : RowCompute.yRowIntegralFast 18 15 17 (RowCompute.rows[0]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_15_17_1 : RowCompute.yRowIntegralFast 18 15 17 (RowCompute.rows[1]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_15_17_2 : RowCompute.yRowIntegralFast 18 15 17 (RowCompute.rows[2]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_15_17_3 : RowCompute.yRowIntegralFast 18 15 17 (RowCompute.rows[3]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_15_17_4 : RowCompute.yRowIntegralFast 18 15 17 (RowCompute.rows[4]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_15_17_5 : RowCompute.yRowIntegralFast 18 15 17 (RowCompute.rows[5]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_15_17_6 : RowCompute.yRowIntegralFast 18 15 17 (RowCompute.rows[6]!) =
    (0 : ℤ) := by
  decide +kernel

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ047_LA.Laughlin_FiniteFlux_ComputeRow1717Batch18
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate

theorem computeRow_18_17_17_0 : RowCompute.yRowIntegralFast 18 17 17 (RowCompute.rows[0]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_17_17_1 : RowCompute.yRowIntegralFast 18 17 17 (RowCompute.rows[1]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_17_17_2 : RowCompute.yRowIntegralFast 18 17 17 (RowCompute.rows[2]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_17_17_3 : RowCompute.yRowIntegralFast 18 17 17 (RowCompute.rows[3]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_17_17_4 : RowCompute.yRowIntegralFast 18 17 17 (RowCompute.rows[4]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_17_17_5 : RowCompute.yRowIntegralFast 18 17 17 (RowCompute.rows[5]!) =
    (0 : ℤ) := by
  decide +kernel

theorem computeRow_18_17_17_6 : RowCompute.yRowIntegralFast 18 17 17 (RowCompute.rows[6]!) =
    (0 : ℤ) := by
  decide +kernel

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ047_LA.Laughlin_FourBody_Basic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate
open scoped BigOperators Matrix

theorem Y_expand (D r s : ℕ) : Y D r s =
    -(yRow D r s (rows[0]!) + (yRow D r s (rows[1]!) +
      (yRow D r s (rows[2]!) + (yRow D r s (rows[3]!) +
        (yRow D r s (rows[4]!) + (yRow D r s (rows[5]!) +
          (yRow D r s (rows[6]!) + 0))))))) / (10^14 : ℚ) := by rfl

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ047_LA.Laughlin_FourBody_Integral
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate

theorem yEntry_eq_integral (D r s t : ℕ) (e f : ℕ × ℕ × ℤ)
    (ht : t ≤ 16) (hT : e.1 + e.2.1 + (f.1 + f.2.1 - t) ≤ 24) :
    yEntry D r s t e f = (yEntryIntegral D r s t e f : ℚ) / arithmeticScale := by
  rcases e with ⟨p,j,a⟩
  rcases f with ⟨q,l,b⟩
  dsimp at hT
  let T := p+j+(q+l-t)
  let z : ℤ := 1-2*((p : ℤ)+(j : ℤ)+(q+l-t : ℕ))+(p : ℤ)+(q : ℤ)-(t : ℤ)+((r : ℤ)+(s : ℤ))/2
  have hz : 0 ≤ 64+z := by dsimp [z,T]; omega
  have hexp : 65-2*((p : ℤ)+(j : ℤ)+(q+l-t : ℕ))+(p : ℤ)+(q : ℤ)-(t : ℤ)+((r : ℤ)+(s : ℤ))/2 = 64+z := by dsimp [z]; ring
  have hp : (2 : ℚ)^((64+z).toNat) = (2 : ℚ)^64 * (2 : ℚ)^z := by
    rw [← zpow_natCast, Int.toNat_of_nonneg hz, zpow_add₀ (by norm_num)]
    norm_num
  have hTD : T-D ≤ 24 := by dsimp [T]; omega
  have hf : ((T-D).factorial : ℚ) * ((24 : ℕ).descFactorial (24-(T-D)) : ℚ) = (Nat.factorial 24 : ℚ) := by
    have hn := Nat.factorial_mul_descFactorial (n := 24) (k := 24-(T-D)) (by omega)
    rw [Nat.sub_sub_self hTD] at hn
    exact_mod_cast hn
  dsimp [yEntry, yEntryIntegral]
  split_ifs with hd
  · change _ = _ / arithmeticScale
    rw [hexp]
    push_cast
    rw [hp]
    change _ = _ / ((2 : ℚ)^64 * (Nat.factorial 24 : ℚ))
    rw [← hf]
    have hn : ((T-D).factorial : ℚ) ≠ 0 := by positivity
    have hm : ((24 : ℕ).descFactorial (24-(T-D)) : ℚ) ≠ 0 := by
      intro h
      rw [h, mul_zero] at hf
      exact (ne_of_gt (show (0 : ℚ) < (Nat.factorial 24 : ℚ) by positivity)) hf.symm
    change _ = _ / ((2 : ℚ)^64 * (((T-D).factorial : ℚ) * ((24 : ℕ).descFactorial (24-(T-D)) : ℚ)))
    field_simp
    ring
  · simp

private theorem sum_integral {Element : Type*} (xs : List Element) (f : Element → ℤ) (c : ℚ) :
    (xs.map (fun x => (f x : ℚ)/c)).sum = ((xs.map f).sum : ℚ)/c := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, add_div]

theorem yRow_eq_integral (D r s : ℕ) (row : ℕ × ℤ × List (ℕ × ℕ × ℤ))
    (ht : row.1 ≤ 16)
    (hT : ∀ e ∈ row.2.2, ∀ f ∈ row.2.2,
      e.1 + e.2.1 + (f.1 + f.2.1 - row.1) ≤ 24) :
    yRow D r s row = (yRowIntegral D r s row : ℚ) / arithmeticScale := by
  unfold yRow yRowIntegral
  calc
    _ = (row.2.2.map (fun e => (row.2.2.map (fun f =>
        (yEntryIntegral D r s row.1 e f : ℚ)/arithmeticScale)).sum)).sum := by
      congr 1
      apply List.map_congr_left
      intro e he
      congr 1
      apply List.map_congr_left
      intro f hf
      exact yEntry_eq_integral D r s row.1 e f ht (hT e he f hf)
    _ = _ := by simp_rw [sum_integral]

theorem rows_integral_bounds : ∀ row ∈ rows, row.1 ≤ 16 ∧
    ∀ e ∈ row.2.2, ∀ f ∈ row.2.2,
      e.1 + e.2.1 + (f.1 + f.2.1 - row.1) ≤ 24 := by
  decide +kernel

theorem source_yRow_eq_integral (D r s n : ℕ) (hn : n < 7) :
    yRow D r s (rows[n]!) = (yRowIntegral D r s (rows[n]!) : ℚ) / arithmeticScale := by
  have hm : rows[n]! ∈ rows := by
    interval_cases n <;> decide +kernel
  exact yRow_eq_integral D r s _ (rows_integral_bounds _ hm).1 (rows_integral_bounds _ hm).2

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ047_LA.Laughlin_FourBody_FastChoose
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate

theorem U_eq_fast (c z T p : ℕ) : U c z T p = UFast c z T p := by
  simp only [U, UFast, Nat.choose_eq_fast_choose]

theorem V_eq_fast (r D T p j k : ℕ) : V r D T p j k = VFast r D T p j k := by
  simp only [V, VFast, U_eq_fast]

theorem yEntryIntegral_eq_fast (D r s t : ℕ) (e f : ℕ × ℕ × ℤ) :
    yEntryIntegral D r s t e f = yEntryIntegralFast D r s t e f := by
  simp only [yEntryIntegral, yEntryIntegralFast, V_eq_fast]

theorem yRowIntegral_eq_fast (D r s : ℕ) (row : ℕ × ℤ × List (ℕ × ℕ × ℤ)) :
    yRowIntegral D r s row = yRowIntegralFast D r s row := by
  simp only [yRowIntegral, yRowIntegralFast, yEntryIntegral_eq_fast]

theorem source_yRow_eq_fastIntegral (D r s n : ℕ) (hn : n < 7) :
    yRow D r s (rows[n]!) = (yRowIntegralFast D r s (rows[n]!) : ℚ) / arithmeticScale := by
  rw [source_yRow_eq_integral D r s n hn, yRowIntegral_eq_fast]

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ047_LA.Laughlin_FourBody_RowBridge
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate

theorem source_yRow_eq_rowCompute (D r s n : ℕ) (hn : n < 7) :
    yRow D r s (rows[n]!) = (RowCompute.yRowIntegralFast D r s (RowCompute.rows[n]!) : ℚ) / arithmeticScale := by
  exact source_yRow_eq_fastIntegral D r s n hn

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ047_LA.Laughlin_FiniteFlux_GramData18
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate
theorem source_error_18_1_1 : Y 18 1 1 = (-3559166385880423516847027379/41943040000000000 : ℚ) := by
  rw [Y_expand, source_yRow_eq_rowCompute 18 1 1 0 (by decide),
    source_yRow_eq_rowCompute 18 1 1 1 (by decide),
    source_yRow_eq_rowCompute 18 1 1 2 (by decide),
    source_yRow_eq_rowCompute 18 1 1 3 (by decide),
    source_yRow_eq_rowCompute 18 1 1 4 (by decide),
    source_yRow_eq_rowCompute 18 1 1 5 (by decide),
    source_yRow_eq_rowCompute 18 1 1 6 (by decide),
    computeRow_18_1_1_0, computeRow_18_1_1_1, computeRow_18_1_1_2, computeRow_18_1_1_3, computeRow_18_1_1_4, computeRow_18_1_1_5, computeRow_18_1_1_6]
  norm_num [arithmeticScale, Nat.factorial]

theorem source_error_18_1_3 : Y 18 1 3 = (43700029260178412251303173/3276800000000000 : ℚ) := by
  rw [Y_expand, source_yRow_eq_rowCompute 18 1 3 0 (by decide),
    source_yRow_eq_rowCompute 18 1 3 1 (by decide),
    source_yRow_eq_rowCompute 18 1 3 2 (by decide),
    source_yRow_eq_rowCompute 18 1 3 3 (by decide),
    source_yRow_eq_rowCompute 18 1 3 4 (by decide),
    source_yRow_eq_rowCompute 18 1 3 5 (by decide),
    source_yRow_eq_rowCompute 18 1 3 6 (by decide),
    computeRow_18_1_3_0, computeRow_18_1_3_1, computeRow_18_1_3_2, computeRow_18_1_3_3, computeRow_18_1_3_4, computeRow_18_1_3_5, computeRow_18_1_3_6]
  norm_num [arithmeticScale, Nat.factorial]

theorem source_error_18_1_5 : Y 18 1 5 = (-157097886646298732847063351/41943040000000000 : ℚ) := by
  rw [Y_expand, source_yRow_eq_rowCompute 18 1 5 0 (by decide),
    source_yRow_eq_rowCompute 18 1 5 1 (by decide),
    source_yRow_eq_rowCompute 18 1 5 2 (by decide),
    source_yRow_eq_rowCompute 18 1 5 3 (by decide),
    source_yRow_eq_rowCompute 18 1 5 4 (by decide),
    source_yRow_eq_rowCompute 18 1 5 5 (by decide),
    source_yRow_eq_rowCompute 18 1 5 6 (by decide),
    computeRow_18_1_5_0, computeRow_18_1_5_1, computeRow_18_1_5_2, computeRow_18_1_5_3, computeRow_18_1_5_4, computeRow_18_1_5_5, computeRow_18_1_5_6]
  norm_num [arithmeticScale, Nat.factorial]

theorem source_error_18_1_7 : Y 18 1 7 = (45795850251189055946275347/20971520000000000 : ℚ) := by
  rw [Y_expand, source_yRow_eq_rowCompute 18 1 7 0 (by decide),
    source_yRow_eq_rowCompute 18 1 7 1 (by decide),
    source_yRow_eq_rowCompute 18 1 7 2 (by decide),
    source_yRow_eq_rowCompute 18 1 7 3 (by decide),
    source_yRow_eq_rowCompute 18 1 7 4 (by decide),
    source_yRow_eq_rowCompute 18 1 7 5 (by decide),
    source_yRow_eq_rowCompute 18 1 7 6 (by decide),
    computeRow_18_1_7_0, computeRow_18_1_7_1, computeRow_18_1_7_2, computeRow_18_1_7_3, computeRow_18_1_7_4, computeRow_18_1_7_5, computeRow_18_1_7_6]
  norm_num [arithmeticScale, Nat.factorial]

theorem source_error_18_1_9 : Y 18 1 9 = (-15768543277252499592049191/5242880000000000 : ℚ) := by
  rw [Y_expand, source_yRow_eq_rowCompute 18 1 9 0 (by decide),
    source_yRow_eq_rowCompute 18 1 9 1 (by decide),
    source_yRow_eq_rowCompute 18 1 9 2 (by decide),
    source_yRow_eq_rowCompute 18 1 9 3 (by decide),
    source_yRow_eq_rowCompute 18 1 9 4 (by decide),
    source_yRow_eq_rowCompute 18 1 9 5 (by decide),
    source_yRow_eq_rowCompute 18 1 9 6 (by decide),
    computeRow_18_1_9_0, computeRow_18_1_9_1, computeRow_18_1_9_2, computeRow_18_1_9_3, computeRow_18_1_9_4, computeRow_18_1_9_5, computeRow_18_1_9_6]
  norm_num [arithmeticScale, Nat.factorial]

theorem source_error_18_1_17 : Y 18 1 17 = (0 : ℚ) := by
  rw [Y_expand, source_yRow_eq_rowCompute 18 1 17 0 (by decide),
    source_yRow_eq_rowCompute 18 1 17 1 (by decide),
    source_yRow_eq_rowCompute 18 1 17 2 (by decide),
    source_yRow_eq_rowCompute 18 1 17 3 (by decide),
    source_yRow_eq_rowCompute 18 1 17 4 (by decide),
    source_yRow_eq_rowCompute 18 1 17 5 (by decide),
    source_yRow_eq_rowCompute 18 1 17 6 (by decide),
    computeRow_18_1_17_0, computeRow_18_1_17_1, computeRow_18_1_17_2, computeRow_18_1_17_3, computeRow_18_1_17_4, computeRow_18_1_17_5, computeRow_18_1_17_6]
  norm_num [arithmeticScale, Nat.factorial]

theorem source_error_18_3_3 : Y 18 3 3 = (-81940194402186836366199549/26214400000000000 : ℚ) := by
  rw [Y_expand, source_yRow_eq_rowCompute 18 3 3 0 (by decide),
    source_yRow_eq_rowCompute 18 3 3 1 (by decide),
    source_yRow_eq_rowCompute 18 3 3 2 (by decide),
    source_yRow_eq_rowCompute 18 3 3 3 (by decide),
    source_yRow_eq_rowCompute 18 3 3 4 (by decide),
    source_yRow_eq_rowCompute 18 3 3 5 (by decide),
    source_yRow_eq_rowCompute 18 3 3 6 (by decide),
    computeRow_18_3_3_0, computeRow_18_3_3_1, computeRow_18_3_3_2, computeRow_18_3_3_3, computeRow_18_3_3_4, computeRow_18_3_3_5, computeRow_18_3_3_6]
  norm_num [arithmeticScale, Nat.factorial]

theorem source_error_18_3_5 : Y 18 3 5 = (5636036629375968042063837/5242880000000000 : ℚ) := by
  rw [Y_expand, source_yRow_eq_rowCompute 18 3 5 0 (by decide),
    source_yRow_eq_rowCompute 18 3 5 1 (by decide),
    source_yRow_eq_rowCompute 18 3 5 2 (by decide),
    source_yRow_eq_rowCompute 18 3 5 3 (by decide),
    source_yRow_eq_rowCompute 18 3 5 4 (by decide),
    source_yRow_eq_rowCompute 18 3 5 5 (by decide),
    source_yRow_eq_rowCompute 18 3 5 6 (by decide),
    computeRow_18_3_5_0, computeRow_18_3_5_1, computeRow_18_3_5_2, computeRow_18_3_5_3, computeRow_18_3_5_4, computeRow_18_3_5_5, computeRow_18_3_5_6]
  norm_num [arithmeticScale, Nat.factorial]

theorem source_error_18_3_7 : Y 18 3 7 = (-2298714004872189626128407/5242880000000000 : ℚ) := by
  rw [Y_expand, source_yRow_eq_rowCompute 18 3 7 0 (by decide),
    source_yRow_eq_rowCompute 18 3 7 1 (by decide),
    source_yRow_eq_rowCompute 18 3 7 2 (by decide),
    source_yRow_eq_rowCompute 18 3 7 3 (by decide),
    source_yRow_eq_rowCompute 18 3 7 4 (by decide),
    source_yRow_eq_rowCompute 18 3 7 5 (by decide),
    source_yRow_eq_rowCompute 18 3 7 6 (by decide),
    computeRow_18_3_7_0, computeRow_18_3_7_1, computeRow_18_3_7_2, computeRow_18_3_7_3, computeRow_18_3_7_4, computeRow_18_3_7_5, computeRow_18_3_7_6]
  norm_num [arithmeticScale, Nat.factorial]

theorem source_error_18_3_9 : Y 18 3 9 = (297813059860269307535181/1638400000000000 : ℚ) := by
  rw [Y_expand, source_yRow_eq_rowCompute 18 3 9 0 (by decide),
    source_yRow_eq_rowCompute 18 3 9 1 (by decide),
    source_yRow_eq_rowCompute 18 3 9 2 (by decide),
    source_yRow_eq_rowCompute 18 3 9 3 (by decide),
    source_yRow_eq_rowCompute 18 3 9 4 (by decide),
    source_yRow_eq_rowCompute 18 3 9 5 (by decide),
    source_yRow_eq_rowCompute 18 3 9 6 (by decide),
    computeRow_18_3_9_0, computeRow_18_3_9_1, computeRow_18_3_9_2, computeRow_18_3_9_3, computeRow_18_3_9_4, computeRow_18_3_9_5, computeRow_18_3_9_6]
  norm_num [arithmeticScale, Nat.factorial]

theorem source_error_18_3_15 : Y 18 3 15 = (856489912851915268585659/327680000000000 : ℚ) := by
  rw [Y_expand, source_yRow_eq_rowCompute 18 3 15 0 (by decide),
    source_yRow_eq_rowCompute 18 3 15 1 (by decide),
    source_yRow_eq_rowCompute 18 3 15 2 (by decide),
    source_yRow_eq_rowCompute 18 3 15 3 (by decide),
    source_yRow_eq_rowCompute 18 3 15 4 (by decide),
    source_yRow_eq_rowCompute 18 3 15 5 (by decide),
    source_yRow_eq_rowCompute 18 3 15 6 (by decide),
    computeRow_18_3_15_0, computeRow_18_3_15_1, computeRow_18_3_15_2, computeRow_18_3_15_3, computeRow_18_3_15_4, computeRow_18_3_15_5, computeRow_18_3_15_6]
  norm_num [arithmeticScale, Nat.factorial]

theorem source_error_18_3_17 : Y 18 3 17 = (0 : ℚ) := by
  rw [Y_expand, source_yRow_eq_rowCompute 18 3 17 0 (by decide),
    source_yRow_eq_rowCompute 18 3 17 1 (by decide),
    source_yRow_eq_rowCompute 18 3 17 2 (by decide),
    source_yRow_eq_rowCompute 18 3 17 3 (by decide),
    source_yRow_eq_rowCompute 18 3 17 4 (by decide),
    source_yRow_eq_rowCompute 18 3 17 5 (by decide),
    source_yRow_eq_rowCompute 18 3 17 6 (by decide),
    computeRow_18_3_17_0, computeRow_18_3_17_1, computeRow_18_3_17_2, computeRow_18_3_17_3, computeRow_18_3_17_4, computeRow_18_3_17_5, computeRow_18_3_17_6]
  norm_num [arithmeticScale, Nat.factorial]

theorem source_error_18_5_5 : Y 18 5 5 = (-17038127051364859101889227/41943040000000000 : ℚ) := by
  rw [Y_expand, source_yRow_eq_rowCompute 18 5 5 0 (by decide),
    source_yRow_eq_rowCompute 18 5 5 1 (by decide),
    source_yRow_eq_rowCompute 18 5 5 2 (by decide),
    source_yRow_eq_rowCompute 18 5 5 3 (by decide),
    source_yRow_eq_rowCompute 18 5 5 4 (by decide),
    source_yRow_eq_rowCompute 18 5 5 5 (by decide),
    source_yRow_eq_rowCompute 18 5 5 6 (by decide),
    computeRow_18_5_5_0, computeRow_18_5_5_1, computeRow_18_5_5_2, computeRow_18_5_5_3, computeRow_18_5_5_4, computeRow_18_5_5_5, computeRow_18_5_5_6]
  norm_num [arithmeticScale, Nat.factorial]

theorem source_error_18_5_7 : Y 18 5 7 = (3236875371562490528333463/20971520000000000 : ℚ) := by
  rw [Y_expand, source_yRow_eq_rowCompute 18 5 7 0 (by decide),
    source_yRow_eq_rowCompute 18 5 7 1 (by decide),
    source_yRow_eq_rowCompute 18 5 7 2 (by decide),
    source_yRow_eq_rowCompute 18 5 7 3 (by decide),
    source_yRow_eq_rowCompute 18 5 7 4 (by decide),
    source_yRow_eq_rowCompute 18 5 7 5 (by decide),
    source_yRow_eq_rowCompute 18 5 7 6 (by decide),
    computeRow_18_5_7_0, computeRow_18_5_7_1, computeRow_18_5_7_2, computeRow_18_5_7_3, computeRow_18_5_7_4, computeRow_18_5_7_5, computeRow_18_5_7_6]
  norm_num [arithmeticScale, Nat.factorial]

theorem source_error_18_5_9 : Y 18 5 9 = (109159200441997398693/5242880000000000 : ℚ) := by
  rw [Y_expand, source_yRow_eq_rowCompute 18 5 9 0 (by decide),
    source_yRow_eq_rowCompute 18 5 9 1 (by decide),
    source_yRow_eq_rowCompute 18 5 9 2 (by decide),
    source_yRow_eq_rowCompute 18 5 9 3 (by decide),
    source_yRow_eq_rowCompute 18 5 9 4 (by decide),
    source_yRow_eq_rowCompute 18 5 9 5 (by decide),
    source_yRow_eq_rowCompute 18 5 9 6 (by decide),
    computeRow_18_5_9_0, computeRow_18_5_9_1, computeRow_18_5_9_2, computeRow_18_5_9_3, computeRow_18_5_9_4, computeRow_18_5_9_5, computeRow_18_5_9_6]
  norm_num [arithmeticScale, Nat.factorial]

theorem source_error_18_5_17 : Y 18 5 17 = (0 : ℚ) := by
  rw [Y_expand, source_yRow_eq_rowCompute 18 5 17 0 (by decide),
    source_yRow_eq_rowCompute 18 5 17 1 (by decide),
    source_yRow_eq_rowCompute 18 5 17 2 (by decide),
    source_yRow_eq_rowCompute 18 5 17 3 (by decide),
    source_yRow_eq_rowCompute 18 5 17 4 (by decide),
    source_yRow_eq_rowCompute 18 5 17 5 (by decide),
    source_yRow_eq_rowCompute 18 5 17 6 (by decide),
    computeRow_18_5_17_0, computeRow_18_5_17_1, computeRow_18_5_17_2, computeRow_18_5_17_3, computeRow_18_5_17_4, computeRow_18_5_17_5, computeRow_18_5_17_6]
  norm_num [arithmeticScale, Nat.factorial]

theorem source_error_18_7_7 : Y 18 7 7 = (-152920142255560594957119/2097152000000000 : ℚ) := by
  rw [Y_expand, source_yRow_eq_rowCompute 18 7 7 0 (by decide),
    source_yRow_eq_rowCompute 18 7 7 1 (by decide),
    source_yRow_eq_rowCompute 18 7 7 2 (by decide),
    source_yRow_eq_rowCompute 18 7 7 3 (by decide),
    source_yRow_eq_rowCompute 18 7 7 4 (by decide),
    source_yRow_eq_rowCompute 18 7 7 5 (by decide),
    source_yRow_eq_rowCompute 18 7 7 6 (by decide),
    computeRow_18_7_7_0, computeRow_18_7_7_1, computeRow_18_7_7_2, computeRow_18_7_7_3, computeRow_18_7_7_4, computeRow_18_7_7_5, computeRow_18_7_7_6]
  norm_num [arithmeticScale, Nat.factorial]

theorem source_error_18_7_9 : Y 18 7 9 = (76480320836604209603463/2621440000000000 : ℚ) := by
  rw [Y_expand, source_yRow_eq_rowCompute 18 7 9 0 (by decide),
    source_yRow_eq_rowCompute 18 7 9 1 (by decide),
    source_yRow_eq_rowCompute 18 7 9 2 (by decide),
    source_yRow_eq_rowCompute 18 7 9 3 (by decide),
    source_yRow_eq_rowCompute 18 7 9 4 (by decide),
    source_yRow_eq_rowCompute 18 7 9 5 (by decide),
    source_yRow_eq_rowCompute 18 7 9 6 (by decide),
    computeRow_18_7_9_0, computeRow_18_7_9_1, computeRow_18_7_9_2, computeRow_18_7_9_3, computeRow_18_7_9_4, computeRow_18_7_9_5, computeRow_18_7_9_6]
  norm_num [arithmeticScale, Nat.factorial]

theorem source_error_18_7_17 : Y 18 7 17 = (0 : ℚ) := by
  rw [Y_expand, source_yRow_eq_rowCompute 18 7 17 0 (by decide),
    source_yRow_eq_rowCompute 18 7 17 1 (by decide),
    source_yRow_eq_rowCompute 18 7 17 2 (by decide),
    source_yRow_eq_rowCompute 18 7 17 3 (by decide),
    source_yRow_eq_rowCompute 18 7 17 4 (by decide),
    source_yRow_eq_rowCompute 18 7 17 5 (by decide),
    source_yRow_eq_rowCompute 18 7 17 6 (by decide),
    computeRow_18_7_17_0, computeRow_18_7_17_1, computeRow_18_7_17_2, computeRow_18_7_17_3, computeRow_18_7_17_4, computeRow_18_7_17_5, computeRow_18_7_17_6]
  norm_num [arithmeticScale, Nat.factorial]

theorem source_error_18_9_9 : Y 18 9 9 = (-59366777784768563477067/655360000000000 : ℚ) := by
  rw [Y_expand, source_yRow_eq_rowCompute 18 9 9 0 (by decide),
    source_yRow_eq_rowCompute 18 9 9 1 (by decide),
    source_yRow_eq_rowCompute 18 9 9 2 (by decide),
    source_yRow_eq_rowCompute 18 9 9 3 (by decide),
    source_yRow_eq_rowCompute 18 9 9 4 (by decide),
    source_yRow_eq_rowCompute 18 9 9 5 (by decide),
    source_yRow_eq_rowCompute 18 9 9 6 (by decide),
    computeRow_18_9_9_0, computeRow_18_9_9_1, computeRow_18_9_9_2, computeRow_18_9_9_3, computeRow_18_9_9_4, computeRow_18_9_9_5, computeRow_18_9_9_6]
  norm_num [arithmeticScale, Nat.factorial]

theorem source_error_18_9_11 : Y 18 9 11 = (50562764756881342854273/327680000000000 : ℚ) := by
  rw [Y_expand, source_yRow_eq_rowCompute 18 9 11 0 (by decide),
    source_yRow_eq_rowCompute 18 9 11 1 (by decide),
    source_yRow_eq_rowCompute 18 9 11 2 (by decide),
    source_yRow_eq_rowCompute 18 9 11 3 (by decide),
    source_yRow_eq_rowCompute 18 9 11 4 (by decide),
    source_yRow_eq_rowCompute 18 9 11 5 (by decide),
    source_yRow_eq_rowCompute 18 9 11 6 (by decide),
    computeRow_18_9_11_0, computeRow_18_9_11_1, computeRow_18_9_11_2, computeRow_18_9_11_3, computeRow_18_9_11_4, computeRow_18_9_11_5, computeRow_18_9_11_6]
  norm_num [arithmeticScale, Nat.factorial]

theorem source_error_18_9_17 : Y 18 9 17 = (0 : ℚ) := by
  rw [Y_expand, source_yRow_eq_rowCompute 18 9 17 0 (by decide),
    source_yRow_eq_rowCompute 18 9 17 1 (by decide),
    source_yRow_eq_rowCompute 18 9 17 2 (by decide),
    source_yRow_eq_rowCompute 18 9 17 3 (by decide),
    source_yRow_eq_rowCompute 18 9 17 4 (by decide),
    source_yRow_eq_rowCompute 18 9 17 5 (by decide),
    source_yRow_eq_rowCompute 18 9 17 6 (by decide),
    computeRow_18_9_17_0, computeRow_18_9_17_1, computeRow_18_9_17_2, computeRow_18_9_17_3, computeRow_18_9_17_4, computeRow_18_9_17_5, computeRow_18_9_17_6]
  norm_num [arithmeticScale, Nat.factorial]

theorem source_error_18_11_17 : Y 18 11 17 = (0 : ℚ) := by
  rw [Y_expand, source_yRow_eq_rowCompute 18 11 17 0 (by decide),
    source_yRow_eq_rowCompute 18 11 17 1 (by decide),
    source_yRow_eq_rowCompute 18 11 17 2 (by decide),
    source_yRow_eq_rowCompute 18 11 17 3 (by decide),
    source_yRow_eq_rowCompute 18 11 17 4 (by decide),
    source_yRow_eq_rowCompute 18 11 17 5 (by decide),
    source_yRow_eq_rowCompute 18 11 17 6 (by decide),
    computeRow_18_11_17_0, computeRow_18_11_17_1, computeRow_18_11_17_2, computeRow_18_11_17_3, computeRow_18_11_17_4, computeRow_18_11_17_5, computeRow_18_11_17_6]
  norm_num [arithmeticScale, Nat.factorial]

theorem source_error_18_13_17 : Y 18 13 17 = (0 : ℚ) := by
  rw [Y_expand, source_yRow_eq_rowCompute 18 13 17 0 (by decide),
    source_yRow_eq_rowCompute 18 13 17 1 (by decide),
    source_yRow_eq_rowCompute 18 13 17 2 (by decide),
    source_yRow_eq_rowCompute 18 13 17 3 (by decide),
    source_yRow_eq_rowCompute 18 13 17 4 (by decide),
    source_yRow_eq_rowCompute 18 13 17 5 (by decide),
    source_yRow_eq_rowCompute 18 13 17 6 (by decide),
    computeRow_18_13_17_0, computeRow_18_13_17_1, computeRow_18_13_17_2, computeRow_18_13_17_3, computeRow_18_13_17_4, computeRow_18_13_17_5, computeRow_18_13_17_6]
  norm_num [arithmeticScale, Nat.factorial]

theorem source_error_18_15_17 : Y 18 15 17 = (0 : ℚ) := by
  rw [Y_expand, source_yRow_eq_rowCompute 18 15 17 0 (by decide),
    source_yRow_eq_rowCompute 18 15 17 1 (by decide),
    source_yRow_eq_rowCompute 18 15 17 2 (by decide),
    source_yRow_eq_rowCompute 18 15 17 3 (by decide),
    source_yRow_eq_rowCompute 18 15 17 4 (by decide),
    source_yRow_eq_rowCompute 18 15 17 5 (by decide),
    source_yRow_eq_rowCompute 18 15 17 6 (by decide),
    computeRow_18_15_17_0, computeRow_18_15_17_1, computeRow_18_15_17_2, computeRow_18_15_17_3, computeRow_18_15_17_4, computeRow_18_15_17_5, computeRow_18_15_17_6]
  norm_num [arithmeticScale, Nat.factorial]

theorem source_error_18_17_17 : Y 18 17 17 = (0 : ℚ) := by
  rw [Y_expand, source_yRow_eq_rowCompute 18 17 17 0 (by decide),
    source_yRow_eq_rowCompute 18 17 17 1 (by decide),
    source_yRow_eq_rowCompute 18 17 17 2 (by decide),
    source_yRow_eq_rowCompute 18 17 17 3 (by decide),
    source_yRow_eq_rowCompute 18 17 17 4 (by decide),
    source_yRow_eq_rowCompute 18 17 17 5 (by decide),
    source_yRow_eq_rowCompute 18 17 17 6 (by decide),
    computeRow_18_17_17_0, computeRow_18_17_17_1, computeRow_18_17_17_2, computeRow_18_17_17_3, computeRow_18_17_17_4, computeRow_18_17_17_5, computeRow_18_17_17_6]
  norm_num [arithmeticScale, Nat.factorial]

theorem error_18_oai : errorRational 18 = candidateY_18 := by
  ext i j
  fin_cases i <;> fin_cases j
  · exact source_error_18_1_1
  · exact source_error_18_1_3
  · exact source_error_18_1_5
  · exact source_error_18_1_7
  · exact source_error_18_1_9
  · exact source_error_18_1_11
  · exact source_error_18_1_13
  · exact source_error_18_1_15
  · exact source_error_18_1_17
  · exact source_error_18_3_1
  · exact source_error_18_3_3
  · exact source_error_18_3_5
  · exact source_error_18_3_7
  · exact source_error_18_3_9
  · exact source_error_18_3_11
  · exact source_error_18_3_13
  · exact source_error_18_3_15
  · exact source_error_18_3_17
  · exact source_error_18_5_1
  · exact source_error_18_5_3
  · exact source_error_18_5_5
  · exact source_error_18_5_7
  · exact source_error_18_5_9
  · exact source_error_18_5_11
  · exact source_error_18_5_13
  · exact source_error_18_5_15
  · exact source_error_18_5_17
  · exact source_error_18_7_1
  · exact source_error_18_7_3
  · exact source_error_18_7_5
  · exact source_error_18_7_7
  · exact source_error_18_7_9
  · exact source_error_18_7_11
  · exact source_error_18_7_13
  · exact source_error_18_7_15
  · exact source_error_18_7_17
  · exact source_error_18_9_1
  · exact source_error_18_9_3
  · exact source_error_18_9_5
  · exact source_error_18_9_7
  · exact source_error_18_9_9
  · exact source_error_18_9_11
  · exact source_error_18_9_13
  · exact source_error_18_9_15
  · exact source_error_18_9_17
  · exact source_error_18_11_1
  · exact source_error_18_11_3
  · exact source_error_18_11_5
  · exact source_error_18_11_7
  · exact source_error_18_11_9
  · exact source_error_18_11_11
  · exact source_error_18_11_13
  · exact source_error_18_11_15
  · exact source_error_18_11_17
  · exact source_error_18_13_1
  · exact source_error_18_13_3
  · exact source_error_18_13_5
  · exact source_error_18_13_7
  · exact source_error_18_13_9
  · exact source_error_18_13_11
  · exact source_error_18_13_13
  · exact source_error_18_13_15
  · exact source_error_18_13_17
  · exact source_error_18_15_1
  · exact source_error_18_15_3
  · exact source_error_18_15_5
  · exact source_error_18_15_7
  · exact source_error_18_15_9
  · exact source_error_18_15_11
  · exact source_error_18_15_13
  · exact source_error_18_15_15
  · exact source_error_18_15_17
  · exact source_error_18_17_1
  · exact source_error_18_17_3
  · exact source_error_18_17_5
  · exact source_error_18_17_7
  · exact source_error_18_17_9
  · exact source_error_18_17_11
  · exact source_error_18_17_13
  · exact source_error_18_17_15
  · exact source_error_18_17_17

end Laughlin.Certificate

end OAI
end

theorem solution : type_of% @OAI.Laughlin.Certificate.error_18_oai := @OAI.Laughlin.Certificate.error_18_oai
